// luahook.cpp — iOS dylib: local Lua host for PUBG Mobile
// Hooks luaL_loadbuffer/luaL_loadbufferx and lua_pcall/lua_pcallk.
// Serves POST /v1.0/lua and GET /status on 127.0.0.1:8765.

#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/nlist.h>
#include <mach-o/loader.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <mutex>
#include <thread>
#include <atomic>
#include <queue>
#include <chrono>

extern "C" int DobbyHook(void* address, void* replace, void** origin);

using lua_State = void;

typedef int  (*luaL_loadbuffer_t)(lua_State*, const char*, size_t, const char*);
typedef int  (*luaL_loadbufferx_t)(lua_State*, const char*, size_t, const char*, const char*);
typedef int  (*lua_pcall_t)(lua_State*, int, int, int);
typedef int  (*lua_pcallk_t)(lua_State*, int, int, int, intptr_t, void*);
typedef const char* (*lua_tolstring_t)(lua_State*, int, size_t*);
typedef void (*lua_settop_t)(lua_State*, int);
typedef int  (*lua_gettop_t)(lua_State*);

static lua_State*          g_L            = nullptr;
static luaL_loadbuffer_t   orig_load      = nullptr;
static luaL_loadbufferx_t  orig_loadx     = nullptr;
static lua_pcall_t         orig_pcall     = nullptr;
static lua_pcallk_t        orig_pcallk    = nullptr;
static lua_tolstring_t     real_tolstring = nullptr;
static lua_settop_t        real_settop    = nullptr;
static lua_gettop_t        real_gettop    = nullptr;

static std::mutex          g_mu;
static std::mutex          g_queue_mu;
static std::mutex          g_result_mu;
static std::queue<std::string> g_queue;
static std::string         g_last_result;
static std::atomic<bool>   g_in_eval{false};

static std::string jesc(const char* s) {
    std::string o = "\"";
    if (!s) { o += "\""; return o; }
    for (const unsigned char* p = (const unsigned char*)s; *p; ++p) {
        switch (*p) {
            case '"':  o += "\\\""; break;
            case '\\': o += "\\\\"; break;
            case '\n': o += "\\n";  break;
            case '\r': o += "\\r";  break;
            case '\t': o += "\\t";  break;
            default:
                if (*p < 0x20) {
                    char b[8];
                    snprintf(b, sizeof b, "\\u%04x", *p);
                    o += b;
                } else o += (char)*p;
        }
    }
    o += "\"";
    return o;
}

static void ascii_lower(std::string& s) {
    for (size_t i = 0; i < s.size(); ++i) {
        char c = s[i];
        if (c >= 'A' && c <= 'Z') s[i] = (char)(c - 'A' + 'a');
    }
}

static void* find_symbol_macho(const char* name) {
    uint32_t count = _dyld_image_count();
    for (uint32_t i = 0; i < count; i++) {
        const struct mach_header* hdr = _dyld_get_image_header(i);
        if (!hdr) continue;
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);
        const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
        if (mh->magic != MH_MAGIC_64) continue;

        const struct load_command* cmd =
            (const struct load_command*)((const char*)hdr + sizeof(struct mach_header_64));
        const struct symtab_command* symtab = nullptr;
        for (uint32_t c = 0; c < mh->ncmds; c++) {
            if (cmd->cmd == LC_SYMTAB) { symtab = (const struct symtab_command*)cmd; break; }
            cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
        }
        if (!symtab) continue;

        const struct nlist_64* syms = (const struct nlist_64*)((const char*)hdr + symtab->symoff);
        const char* strs = (const char*)hdr + symtab->stroff;
        for (uint32_t s = 0; s < symtab->nsyms; s++) {
            const struct nlist_64* sym = &syms[s];
            if (sym->n_un.n_strx == 0) continue;
            if ((sym->n_type & N_TYPE) != N_SECT) continue;
            const char* sname = strs + sym->n_un.n_strx;
            if (sname[0] == '_') sname++;
            if (strcmp(sname, name) == 0)
                return (void*)((intptr_t)sym->n_value + slide);
        }
    }
    return nullptr;
}

static void* resolve_sym(const char* name) {
    void* p = dlsym(RTLD_DEFAULT, name);
    if (p) return p;
    return find_symbol_macho(name);
}

static void run_pending_eval(lua_State* L) {
    if (g_in_eval.exchange(true)) return;
    if (!L || !orig_load || !orig_pcall || !real_tolstring || !real_settop || !real_gettop) {
        g_in_eval = false;
        return;
    }
    std::string code;
    {
        std::lock_guard<std::mutex> lk(g_queue_mu);
        if (g_queue.empty()) { g_in_eval = false; return; }
        code = g_queue.front();
        g_queue.pop();
    }
    int saved_top = real_gettop(L);
    int r1 = orig_load(L, code.c_str(), code.size(), "=injected");
    std::string out;
    if (r1 != 0) {
        const char* e = real_tolstring(L, -1, nullptr);
        out = "{\"error\":" + jesc(e ? e : "load failed") + "}";
    } else {
        int r2 = orig_pcall(L, 0, 1, 0);
        if (r2 != 0) {
            const char* e = real_tolstring(L, -1, nullptr);
            out = "{\"error\":" + jesc(e ? e : "pcall failed") + "}";
        } else {
            const char* res = real_tolstring(L, -1, nullptr);
            out = "{\"result\":" + jesc(res ? res : "") + "}";
        }
    }
    real_settop(L, saved_top);
    {
        std::lock_guard<std::mutex> lk(g_result_mu);
        g_last_result = out;
    }
    g_in_eval = false;
}

static int hook_loadbuffer(lua_State* L, const char* b, size_t n, const char* name) {
    if (!g_L) { std::lock_guard<std::mutex> lk(g_mu); if (!g_L) g_L = L; }
    return orig_load(L, b, n, name);
}
static int hook_loadbufferx(lua_State* L, const char* b, size_t n, const char* name, const char* mode) {
    if (!g_L) { std::lock_guard<std::mutex> lk(g_mu); if (!g_L) g_L = L; }
    return orig_loadx(L, b, n, name, mode);
}
static int hook_pcall(lua_State* L, int nargs, int nresults, int errfunc) {
    if (!g_L) { std::lock_guard<std::mutex> lk(g_mu); if (!g_L) g_L = L; }
    run_pending_eval(L);
    return orig_pcall(L, nargs, nresults, errfunc);
}
static int hook_pcallk(lua_State* L, int nargs, int nresults, int errfunc,
                       intptr_t ctx, void* k) {
    if (!g_L) { std::lock_guard<std::mutex> lk(g_mu); if (!g_L) g_L = L; }
    run_pending_eval(L);
    return orig_pcallk(L, nargs, nresults, errfunc, ctx, k);
}

static std::string unescape_json_string(const std::string& in, size_t pos) {
    std::string out;
    for (size_t i = pos; i < in.size(); ++i) {
        char c = in[i];
        if (c == '"') break;
        if (c == '\\' && i + 1 < in.size()) {
            char n = in[++i];
            switch (n) {
                case 'n': out += '\n'; break;
                case 'r': out += '\r'; break;
                case 't': out += '\t'; break;
                case '"': out += '"';  break;
                case '\\': out += '\\'; break;
                case '/': out += '/';  break;
                case 'u':
                    if (i + 4 < in.size()) i += 4;
                    out += '?';
                    break;
                default: out += n;
            }
        } else out += c;
    }
    return out;
}

static std::string extract_code(const std::string& body) {
    size_t p = body.find("\"code\"");
    if (p == std::string::npos) return "";
    p = body.find(':', p);
    if (p == std::string::npos) return "";
    p = body.find('"', p);
    if (p == std::string::npos) return "";
    return unescape_json_string(body, p + 1);
}

static void reply(int fd, int code, const std::string& body) {
    std::string r =
        "HTTP/1.1 " + std::to_string(code) + " OK\r\n"
        "Content-Type: application/json\r\n"
        "Access-Control-Allow-Origin: *\r\n"
        "Access-Control-Allow-Headers: Content-Type\r\n"
        "Access-Control-Allow-Methods: POST, GET, OPTIONS\r\n"
        "Content-Length: " + std::to_string(body.size()) + "\r\n"
        "Connection: close\r\n\r\n" + body;
    send(fd, r.data(), r.size(), 0);
}

static void handle_client(int fd) {
    std::string req;
    char buf[8192];
    while (req.find("\r\n\r\n") == std::string::npos) {
        ssize_t n = recv(fd, buf, sizeof(buf), 0);
        if (n <= 0) { close(fd); return; }
        req.append(buf, n);
        if (req.size() > (1 << 20)) { close(fd); return; }
    }
    size_t hdr_end = req.find("\r\n\r\n") + 4;
    std::string headers = req.substr(0, hdr_end);
    std::string body = req.substr(hdr_end);

    size_t cl = 0;
    std::string hl = headers;
    ascii_lower(hl);
    size_t cp = hl.find("content-length:");
    if (cp != std::string::npos) cl = (size_t)atoll(hl.c_str() + cp + 15);
    while (body.size() < cl) {
        ssize_t n = recv(fd, buf, sizeof(buf), 0);
        if (n <= 0) break;
        body.append(buf, n);
    }

    std::string line = req.substr(0, req.find("\r\n"));
    bool is_post = line.rfind("POST ", 0) == 0;
    bool is_get  = line.rfind("GET ", 0) == 0;
    bool is_opt  = line.rfind("OPTIONS ", 0) == 0;
    std::string path = "";
    {
        size_t a = line.find(' ');
        size_t b = line.find(' ', a + 1);
        if (a != std::string::npos && b != std::string::npos)
            path = line.substr(a + 1, b - a - 1);
    }

    if (is_opt) { reply(fd, 204, ""); close(fd); return; }

    if (is_get && path == "/status") {
        char sbuf[256];
        snprintf(sbuf, sizeof sbuf,
            "{\"luaState\":%s,\"loadbuffer\":\"%p\",\"loadbufferx\":\"%p\","
            "\"pcall\":\"%p\",\"pcallk\":\"%p\",\"tolstring\":\"%p\","
            "\"settop\":\"%p\",\"gettop\":\"%p\"}",
            g_L ? "true" : "false",
            (void*)orig_load, (void*)orig_loadx,
            (void*)orig_pcall, (void*)orig_pcallk,
            (void*)real_tolstring, (void*)real_settop, (void*)real_gettop);
        reply(fd, 200, sbuf);
        close(fd); return;
    }

    if (is_post && path == "/v1.0/lua") {
        std::string code = extract_code(body);
        if (code.empty()) { reply(fd, 200, "{\"error\":\"empty code\"}"); close(fd); return; }
        {
            std::lock_guard<std::mutex> lk(g_queue_mu);
            g_queue.push(code);
        }
        {
            std::lock_guard<std::mutex> lk(g_result_mu);
            g_last_result.clear();
        }
        auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
        while (std::chrono::steady_clock::now() < deadline) {
            std::string res;
            {
                std::lock_guard<std::mutex> lk(g_result_mu);
                if (!g_last_result.empty()) {
                    res = g_last_result;
                    g_last_result.clear();
                }
            }
            if (!res.empty()) { reply(fd, 200, res); close(fd); return; }
            std::this_thread::sleep_for(std::chrono::milliseconds(50));
        }
        reply(fd, 200, "{\"error\":\"eval timeout — trigger Lua in game\"}");
        close(fd); return;
    }
    reply(fd, 404, "{\"error\":\"not found\"}");
    close(fd);
}

static void server_thread() {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    int yes = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_port = htons(8765);
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(s, (sockaddr*)&a, sizeof(a)) != 0) { close(s); return; }
    listen(s, 16);
    for (;;) {
        int c = accept(s, nullptr, nullptr);
        if (c < 0) continue;
        std::thread([c] { handle_client(c); }).detach();
    }
}

__attribute__((constructor))
static void luahost_init() {
    real_tolstring = (lua_tolstring_t)resolve_sym("lua_tolstring");
    real_settop    = (lua_settop_t)resolve_sym("lua_settop");
    real_gettop    = (lua_gettop_t)resolve_sym("lua_gettop");

    void* load  = resolve_sym("luaL_loadbuffer");
    void* loadx = resolve_sym("luaL_loadbufferx");
    void* pcall = resolve_sym("lua_pcall");
    void* pcallk = resolve_sym("lua_pcallk");

    if (load)   DobbyHook(load,  (void*)hook_loadbuffer,  (void**)&orig_load);
    if (loadx)  DobbyHook(loadx, (void*)hook_loadbufferx, (void**)&orig_loadx);
    if (pcall)  DobbyHook(pcall, (void*)hook_pcall,       (void**)&orig_pcall);
    if (pcallk) DobbyHook(pcallk,(void*)hook_pcallk,      (void**)&orig_pcallk);

    std::thread(server_thread).detach();
}
