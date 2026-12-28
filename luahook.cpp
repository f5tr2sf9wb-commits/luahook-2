// luahook.cpp — iOS dylib: local Lua host for PUBG Mobile
// Safe delayed init (no work in constructor), LAN HTTP on 0.0.0.0:8765.
// Logs to Documents/luahook.log.

#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/nlist.h>
#include <mach-o/loader.h>
#include <mach/mach.h>
#include <mach/vm_map.h>
#include <sys/types.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <pthread.h>
#include <cerrno>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <utility>
#include <mutex>
#include <thread>
#include <atomic>
#include <deque>
#include <chrono>

extern "C" int DobbyHook(void* address, void* replace, void** origin);

using lua_State = void;

typedef int (*luaL_loadbuffer_t)(lua_State*, const char*, size_t, const char*);
typedef int (*luaL_loadbufferx_t)(lua_State*, const char*, size_t, const char*, const char*);
typedef int (*lua_pcall_t)(lua_State*, int, int, int);
typedef int (*lua_pcallk_t)(lua_State*, int, int, int, intptr_t, void*);
typedef const char* (*lua_tolstring_t)(lua_State*, int, size_t*);
typedef void (*lua_settop_t)(lua_State*, int);
typedef int (*lua_gettop_t)(lua_State*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;
static constexpr size_t kMaxBody = 1 << 20;
static constexpr int kEvalTimeoutSec = 5;

static std::atomic<lua_State*> g_L{nullptr};
static luaL_loadbuffer_t orig_load = nullptr;
static luaL_loadbufferx_t orig_loadx = nullptr;
static lua_pcall_t orig_pcall = nullptr;
static lua_pcallk_t orig_pcallk = nullptr;
static lua_tolstring_t real_tolstring = nullptr;
static lua_settop_t real_settop = nullptr;
static lua_gettop_t real_gettop = nullptr;

struct Job { uint64_t id; std::string code; };

static std::mutex g_queue_mu, g_result_mu, g_req_mu;
static std::deque<Job> g_queue;
static std::atomic<size_t> g_pending{0};
static std::atomic<uint64_t> g_next_id{1};
static uint64_t g_result_id = 0;
static std::string g_result;
static std::atomic<bool> g_in_eval{false};

static void logline(const std::string& s) {
    const char* h = getenv("HOME");
    if (!h) return;
    std::string p = std::string(h) + "/Documents/luahook.log";
    FILE* f = fopen(p.c_str(), "a");
    if (f) {
        fprintf(f, "%s\n", s.c_str());
        fclose(f);
    }
}

static std::string jesc(const char* s) {
    std::string o = "\"";
    if (!s) { o += "\""; return o; }
    for (const unsigned char* p = (const unsigned char*)s; *p; ++p) {
        switch (*p) {
            case '"': o += "\\\""; break;
            case '\\': o += "\\\\"; break;
            case '\n': o += "\\n"; break;
            case '\r': o += "\\r"; break;
            case '\t': o += "\\t"; break;
            default:
                if (*p < 0x20) { char b[8]; snprintf(b, sizeof b, "\\u%04x", *p); o += b; }
                else o += (char)*p;
        }
    }
    o += "\"";
    return o;
}

static void ascii_lower(std::string& s) {
    for (size_t i = 0; i < s.size(); ++i)
        if (s[i] >= 'A' && s[i] <= 'Z') s[i] = (char)(s[i] - 'A' + 'a');
}

static void* find_symbol_macho(const char* name) {
    uint32_t count = _dyld_image_count();
    for (uint32_t i = 0; i < count; i++) {
        const char* iname = _dyld_get_image_name(i);
        if (iname && (strncmp(iname, "/usr/", 5) == 0 ||
                      strncmp(iname, "/System/", 8) == 0 ||
                      strncmp(iname, "/private/preboot/", 17) == 0))
            continue;

        const struct mach_header* hdr = _dyld_get_image_header(i);
        if (!hdr) continue;
        const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
        if (mh->magic != MH_MAGIC_64) continue;
        if (mh->ncmds == 0 || mh->ncmds > 10000) continue;
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);

        const struct symtab_command* symtab = nullptr;
        const struct segment_command_64* linkedit = nullptr;
        const struct load_command* cmd =
            (const struct load_command*)((const char*)hdr + sizeof(struct mach_header_64));
        for (uint32_t c = 0; c < mh->ncmds; c++) {
            if (cmd->cmdsize < sizeof(struct load_command)) break;
            if (cmd->cmd == LC_SYMTAB) {
                symtab = (const struct symtab_command*)cmd;
            } else if (cmd->cmd == LC_SEGMENT_64) {
                const struct segment_command_64* sg = (const struct segment_command_64*)cmd;
                if (strncmp(sg->segname, "__LINKEDIT", 16) == 0) linkedit = sg;
            }
            cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
        }
        if (!symtab || !linkedit || symtab->nsyms == 0 || symtab->strsize == 0) continue;

        uint64_t le_lo = linkedit->fileoff;
        uint64_t le_hi = linkedit->fileoff + linkedit->filesize;
        uint64_t sym_end = (uint64_t)symtab->symoff + (uint64_t)symtab->nsyms * sizeof(struct nlist_64);
        uint64_t str_end = (uint64_t)symtab->stroff + symtab->strsize;
        if (symtab->symoff < le_lo || sym_end > le_hi ||
            symtab->stroff < le_lo || str_end > le_hi)
            continue;
        if (linkedit->vmaddr < linkedit->fileoff) continue;

        uintptr_t base = (uintptr_t)slide + (uintptr_t)linkedit->vmaddr - (uintptr_t)linkedit->fileoff;
        const struct nlist_64* syms = (const struct nlist_64*)(base + symtab->symoff);
        const char* strs = (const char*)(base + symtab->stroff);
        for (uint32_t s = 0; s < symtab->nsyms; s++) {
            const struct nlist_64* sym = &syms[s];
            if (sym->n_un.n_strx == 0 || sym->n_un.n_strx >= symtab->strsize) continue;
            if (sym->n_type & N_STAB) continue;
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
    const char* libs[] = {
        "libShadowTrackerExtra.so", "libUE4.so", "libcocos2dlua.so",
        "libluajit.so", "liblua.so", nullptr
    };
    for (int i = 0; libs[i]; ++i) {
        void* h = dlopen(libs[i], RTLD_NOW | RTLD_NOLOAD);
        if (h) {
            p = dlsym(h, name);
            if (p) return p;
        }
    }
    return find_symbol_macho(name);
}

static bool eval_ready() {
    return (orig_load || orig_loadx) && (orig_pcall || orig_pcallk) &&
           real_tolstring && real_settop && real_gettop;
}

static int do_load(lua_State* L, const std::string& c) {
    if (orig_loadx) return orig_loadx(L, c.c_str(), c.size(), "=injected", nullptr);
    return orig_load(L, c.c_str(), c.size(), "=injected");
}
static int do_pcall(lua_State* L) {
    if (orig_pcallk) return orig_pcallk(L, 0, 1, 0, 0, nullptr);
    return orig_pcall(L, 0, 1, 0);
}

static void run_pending_eval(lua_State* L) {
    if (g_pending.load(std::memory_order_relaxed) == 0) return;
    if (!L || !eval_ready()) return;
    if (g_in_eval.exchange(true)) return;

    Job job{0, std::string()};
    bool have = false;
    {
        std::lock_guard<std::mutex> lk(g_queue_mu);
        if (!g_queue.empty()) {
            job = std::move(g_queue.front());
            g_queue.pop_front();
            g_pending.store(g_queue.size());
            have = true;
        }
    }
    if (!have) { g_in_eval = false; return; }

    int saved_top = real_gettop(L);
    std::string out;
    int r1 = do_load(L, job.code);
    if (r1 != 0) {
        const char* e = real_tolstring(L, -1, nullptr);
        out = "{\"error\":" + jesc(e ? e : "load failed") + "}";
    } else {
        int r2 = do_pcall(L);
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
        g_result_id = job.id;
        g_result = std::move(out);
    }
    g_in_eval = false;
}

static inline void remember_state(lua_State* L) {
    lua_State* expected = nullptr;
    g_L.compare_exchange_strong(expected, L);
}

static int hook_loadbuffer(lua_State* L, const char* b, size_t n, const char* name) {
    remember_state(L);
    return orig_load(L, b, n, name);
}
static int hook_loadbufferx(lua_State* L, const char* b, size_t n, const char* name, const char* mode) {
    remember_state(L);
    return orig_loadx(L, b, n, name, mode);
}
static int hook_pcall(lua_State* L, int nargs, int nresults, int errfunc) {
    remember_state(L);
    run_pending_eval(L);
    return orig_pcall(L, nargs, nresults, errfunc);
}
static int hook_pcallk(lua_State* L, int nargs, int nresults, int errfunc,
                       intptr_t ctx, void* k) {
    remember_state(L);
    run_pending_eval(L);
    return orig_pcallk(L, nargs, nresults, errfunc, ctx, k);
}

static void append_utf8(std::string& o, uint32_t cp) {
    if (cp < 0x80) o += (char)cp;
    else if (cp < 0x800) {
        o += (char)(0xC0 | (cp >> 6));
        o += (char)(0x80 | (cp & 0x3F));
    } else if (cp < 0x10000) {
        o += (char)(0xE0 | (cp >> 12));
        o += (char)(0x80 | ((cp >> 6) & 0x3F));
        o += (char)(0x80 | (cp & 0x3F));
    } else {
        o += (char)(0xF0 | (cp >> 18));
        o += (char)(0x80 | ((cp >> 12) & 0x3F));
        o += (char)(0x80 | ((cp >> 6) & 0x3F));
        o += (char)(0x80 | (cp & 0x3F));
    }
}

static int hex4(const std::string& s, size_t pos) {
    if (pos + 4 > s.size()) return -1;
    int v = 0;
    for (size_t k = 0; k < 4; ++k) {
        char c = s[pos + k];
        int d;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
        else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
        else return -1;
        v = (v << 4) | d;
    }
    return v;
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
                case 'b': out += '\b'; break;
                case 'f': out += '\f'; break;
                case '"': out += '"'; break;
                case '\\': out += '\\'; break;
                case '/': out += '/'; break;
                case 'u': {
                    int h = hex4(in, i + 1);
                    if (h < 0) { out += '?'; break; }
                    i += 4;
                    uint32_t cp = (uint32_t)h;
                    if (cp >= 0xD800 && cp <= 0xDBFF && i + 2 < in.size() &&
                        in[i + 1] == '\\' && in[i + 2] == 'u') {
                        int lo = hex4(in, i + 3);
                        if (lo >= 0xDC00 && lo <= 0xDFFF) {
                            cp = 0x10000 + ((cp - 0xD800) << 10) + (uint32_t)(lo - 0xDC00);
                            i += 6;
                        }
                    }
                    append_utf8(out, cp);
                    break;
                }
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

static const char* status_text(int code) {
    switch (code) {
        case 200: return "OK";
        case 204: return "No Content";
        case 400: return "Bad Request";
        case 404: return "Not Found";
        case 413: return "Payload Too Large";
        case 431: return "Request Header Fields Too Large";
        default: return "Error";
    }
}

struct Fd {
    int v;
    explicit Fd(int f) : v(f) {}
    ~Fd() { if (v >= 0) close(v); }
    Fd(const Fd&) = delete;
    Fd& operator=(const Fd&) = delete;
};

static void reply(int fd, int code, const std::string& body) {
    std::string r =
        "HTTP/1.1 " + std::to_string(code) + " " + status_text(code) + "\r\n"
        "Content-Type: application/json\r\n"
        "Access-Control-Allow-Origin: *\r\n"
        "Access-Control-Allow-Headers: Content-Type\r\n"
        "Access-Control-Allow-Methods: POST, GET, OPTIONS\r\n"
        "Content-Length: " + std::to_string(body.size()) + "\r\n"
        "Connection: close\r\n\r\n" + body;
    send(fd, r.data(), r.size(), 0);
}

static void handle_eval(int fd, const std::string& code) {
    std::lock_guard<std::mutex> rk(g_req_mu);

    if (!eval_ready()) {
        reply(fd, 200, "{\"error\":\"lua api not resolved or not hooked, see /status\"}");
        return;
    }
    if (!g_L.load()) {
        reply(fd, 200, "{\"error\":\"no lua state seen yet, trigger Lua in game\"}");
        return;
    }

    uint64_t id = g_next_id.fetch_add(1);
    {
        std::lock_guard<std::mutex> lk(g_queue_mu);
        g_queue.push_back(Job{id, code});
        g_pending.store(g_queue.size());
    }

    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(kEvalTimeoutSec);
    while (std::chrono::steady_clock::now() < deadline) {
        std::string res;
        bool found = false;
        {
            std::lock_guard<std::mutex> lk(g_result_mu);
            if (g_result_id == id) {
                res = std::move(g_result);
                g_result.clear();
                found = true;
            }
        }
        if (found) { reply(fd, 200, res); return; }
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
    }

    {
        std::lock_guard<std::mutex> lk(g_queue_mu);
        for (auto it = g_queue.begin(); it != g_queue.end(); ++it) {
            if (it->id == id) { g_queue.erase(it); break; }
        }
        g_pending.store(g_queue.size());
    }
    reply(fd, 200, "{\"error\":\"eval timeout, trigger Lua in game\"}");
}

static void handle_client(int cfd) {
    Fd fd(cfd);
    int yes = 1;
    setsockopt(cfd, SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof yes);
    timeval tv{};
    tv.tv_sec = 5;
    setsockopt(cfd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);

    std::string req;
    char buf[8192];
    while (req.find("\r\n\r\n") == std::string::npos) {
        if (req.size() > kMaxHeader) { reply(cfd, 431, "{\"error\":\"headers too large\"}"); return; }
        ssize_t n = recv(cfd, buf, sizeof(buf), 0);
        if (n <= 0) return;
        req.append(buf, (size_t)n);
    }
    size_t hdr_end = req.find("\r\n\r\n") + 4;
    std::string headers = req.substr(0, hdr_end);
    std::string body = req.substr(hdr_end);

    size_t cl = 0;
    std::string hl = headers;
    ascii_lower(hl);
    size_t cp = hl.find("content-length:");
    if (cp != std::string::npos) {
        unsigned long long v = strtoull(hl.c_str() + cp + 15, nullptr, 10);
        if (v > kMaxBody) { reply(cfd, 413, "{\"error\":\"body too large\"}"); return; }
        cl = (size_t)v;
    }
    while (body.size() < cl) {
        ssize_t n = recv(cfd, buf, sizeof(buf), 0);
        if (n <= 0) { reply(cfd, 400, "{\"error\":\"incomplete body\"}"); return; }
        body.append(buf, (size_t)n);
    }

    std::string line = req.substr(0, req.find("\r\n"));
    bool is_post = line.rfind("POST ", 0) == 0;
    bool is_get = line.rfind("GET ", 0) == 0;
    bool is_opt = line.rfind("OPTIONS ", 0) == 0;
    std::string path;
    {
        size_t a = line.find(' ');
        size_t b = (a == std::string::npos) ? std::string::npos : line.find(' ', a + 1);
        if (a != std::string::npos && b != std::string::npos)
            path = line.substr(a + 1, b - a - 1);
    }

    if (is_opt) { reply(cfd, 204, ""); return; }

    if (is_get && path == "/status") {
        char sbuf[640];
        snprintf(sbuf, sizeof sbuf,
            "{\"luaState\":%s,\"evalReady\":%s,\"loadbuffer\":\"%p\",\"loadbufferx\":\"%p\","
            "\"pcall\":\"%p\",\"pcallk\":\"%p\",\"tolstring\":\"%p\","
            "\"settop\":\"%p\",\"gettop\":\"%p\"}",
            g_L.load() ? "true" : "false",
            eval_ready() ? "true" : "false",
            (void*)orig_load, (void*)orig_loadx,
            (void*)orig_pcall, (void*)orig_pcallk,
            (void*)real_tolstring, (void*)real_settop, (void*)real_gettop);
        reply(cfd, 200, sbuf);
        return;
    }

    if (is_post && path == "/v1.0/lua") {
        std::string code = extract_code(body);
        if (code.empty()) { reply(cfd, 200, "{\"error\":\"empty code\"}"); return; }
        handle_eval(cfd, code);
        return;
    }
    reply(cfd, 404, "{\"error\":\"not found\"}");
}

static void server_thread() {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    if (s < 0) { logline("socket fail"); return; }
    int yes = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_port = htons(kPort);
    a.sin_addr.s_addr = htonl(INADDR_ANY);
    if (bind(s, (sockaddr*)&a, sizeof(a)) != 0) {
        logline(std::string("bind fail errno=") + std::to_string(errno));
        close(s);
        return;
    }
    if (listen(s, 16) != 0) {
        logline(std::string("listen fail errno=") + std::to_string(errno));
        close(s);
        return;
    }
    logline("bind ok port 8765");
    for (;;) {
        int c = accept(s, nullptr, nullptr);
        if (c < 0) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
        try { std::thread([c] { handle_client(c); }).detach(); }
        catch (...) { close(c); }
    }
}

static bool can_patch(void* addr) {
    if (!addr) return false;
    uintptr_t page = (uintptr_t)addr & ~(uintptr_t)(getpagesize() - 1);
    vm_size_t sz = (vm_size_t)getpagesize();
    kern_return_t kr = vm_protect(mach_task_self(), page, sz, false,
                                  VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE | VM_PROT_COPY);
    if (kr != KERN_SUCCESS) return false;
    vm_protect(mach_task_self(), page, sz, false, VM_PROT_READ | VM_PROT_EXECUTE);
    return true;
}

static void install_hook(const char* name, void* target, void* replace, void** orig) {
    if (!target) { logline(std::string(name) + " not found"); return; }
    if (!can_patch(target)) { logline(std::string(name) + " not patchable (TXM)"); return; }
    if (DobbyHook(target, replace, orig) != 0) {
        logline(std::string(name) + " DobbyHook failed");
        *orig = nullptr;
    } else {
        logline(std::string(name) + " hooked");
    }
}

// ---- delayed init with infinite retry + diagnostics ----------------------

static std::atomic<bool> g_server_started{false};
static std::atomic<bool> g_install_tried{false};

static void log_probe() {
    const char* names[] = {
        "luaL_loadbuffer","luaL_loadbufferx","lua_load",
        "lua_pcall","lua_pcallk","lua_call","lua_callk",
        "lua_tolstring","lua_settop","lua_gettop",
        "lua_pushstring","lua_getglobal","luaL_newstate",
        "lua_newstate","lua_close", nullptr
    };
    for (int i = 0; names[i]; ++i) {
        void* p = resolve_sym(names[i]);
        logline(std::string("probe ") + names[i] + " = " +
                std::to_string((unsigned long long)(uintptr_t)p));
    }
}

static void log_images() {
    uint32_t count = _dyld_image_count();
    logline("images=" + std::to_string(count));
    for (uint32_t i = 0; i < count; i++) {
        const char* iname = _dyld_get_image_name(i);
        if (!iname) continue;
        if (strncmp(iname, "/usr/", 5) == 0 || strncmp(iname, "/System/", 8) == 0 ||
            strncmp(iname, "/private/preboot/", 17) == 0)
            continue;
        const struct mach_header* hdr = _dyld_get_image_header(i);
        if (!hdr) continue;
        const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
        if (mh->magic != MH_MAGIC_64) continue;

        const struct symtab_command* symtab = nullptr;
        const struct load_command* cmd =
            (const struct load_command*)((const char*)hdr + sizeof(struct mach_header_64));
        for (uint32_t c = 0; c < mh->ncmds; c++) {
            if (cmd->cmdsize < sizeof(struct load_command)) break;
            if (cmd->cmd == LC_SYMTAB) { symtab = (const struct symtab_command*)cmd; break; }
            cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
        }
        if (!symtab) {
            logline(std::string("img ") + iname + " no_symtab");
        } else {
            logline(std::string("img ") + iname + " nsyms=" + std::to_string(symtab->nsyms));
        }
    }
}

static void try_install_hooks() {
    real_tolstring = (lua_tolstring_t)resolve_sym("lua_tolstring");
    real_settop = (lua_settop_t)resolve_sym("lua_settop");
    real_gettop = (lua_gettop_t)resolve_sym("lua_gettop");

    void* load = resolve_sym("luaL_loadbuffer");
    void* loadx = resolve_sym("luaL_loadbufferx");
    void* pcall = resolve_sym("lua_pcall");
    void* pcallk = resolve_sym("lua_pcallk");

    if ((load || loadx) && (pcall || pcallk) &&
        real_tolstring && real_settop && real_gettop) {
        if (!g_install_tried.exchange(true)) {
            logline("all lua symbols found, installing hooks");
            install_hook("luaL_loadbuffer", load, (void*)hook_loadbuffer, (void**)&orig_load);
            install_hook("luaL_loadbufferx", loadx, (void*)hook_loadbufferx, (void**)&orig_loadx);
            install_hook("lua_pcall", pcall, (void*)hook_pcall, (void**)&orig_pcall);
            install_hook("lua_pcallk", pcallk, (void*)hook_pcallk, (void**)&orig_pcallk);
        }
    }
}

static void* init_thread_entry(void*) {
    sleep(3);
    logline("late_init start");
    logline("starting server");
    if (!g_server_started.exchange(true)) {
        std::thread(server_thread).detach();
    }

    int ticks = 0;
    bool probed = false;
    for (;;) {
        if (!eval_ready()) try_install_hooks();
        if (eval_ready()) {
            logline("hooks ready");
            break;
        }
        if (!probed && ticks == 5) {
            probed = true;
            log_probe();
            log_images();
        }
        sleep(1);
        ticks++;
    }
    return nullptr;
}

__attribute__((constructor))
static void luahost_init() {
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread_entry, nullptr) == 0)
        pthread_detach(t);
}
