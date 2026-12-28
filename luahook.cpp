// luahook.cpp — iOS dylib: local Lua host for PUBG Mobile
// Scans main binary for luaL_Reg table ("pcall"/"collectgarbage"/"loadstring"),
// traces BL targets to find lua_pcallk + luaL_loadbufferx.
// LAN HTTP on 0.0.0.0:8765. Logs to Documents/luahook.log.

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
#include <vector>
#include <algorithm>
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

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;
static constexpr size_t kMaxBody = 1 << 20;
static constexpr int kEvalTimeoutSec = 5;
static int g_top_off = 24;

static std::atomic<lua_State*> g_L{nullptr};
static luaL_loadbuffer_t orig_load = nullptr;
static luaL_loadbufferx_t orig_loadx = nullptr;
static lua_pcall_t orig_pcall = nullptr;
static lua_pcallk_t orig_pcallk = nullptr;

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
    if (f) { fprintf(f, "%s\n", s.c_str()); fclose(f); }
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
    o += "\""; return o;
}
static void ascii_lower(std::string& s) {
    for (size_t i = 0; i < s.size(); ++i)
        if (s[i] >= 'A' && s[i] <= 'Z') s[i] = (char)(s[i] - 'A' + 'a');
}
static inline uintptr_t strip_pac(uintptr_t p) { return p & 0x0000FFFFFFFFFFFFULL; }

// ---- Mach-O main binary scanner --------------------------------------------

struct SegRange { uintptr_t lo, hi; };
struct MainInfo {
    bool ok = false;
    intptr_t slide = 0;
    uintptr_t text_lo = 0, text_hi = 0;
    uintptr_t cstr_lo = 0, cstr_hi = 0;
    std::vector<SegRange> data;
};
static MainInfo g_m;

static void init_main() {
    if (g_m.ok) return;
    const struct mach_header* hdr = _dyld_get_image_header(0);
    if (!hdr) { logline("init_main: no hdr"); return; }
    const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
    if (mh->magic != MH_MAGIC_64) { logline("init_main: not 64"); return; }
    g_m.slide = _dyld_get_image_vmaddr_slide(0);
    logline(std::string("init_main: ") + _dyld_get_image_name(0) + " slide=" + std::to_string(g_m.slide));

    const struct load_command* cmd =
        (const struct load_command*)((const char*)hdr + sizeof(struct mach_header_64));
    for (uint32_t c = 0; c < mh->ncmds; c++) {
        if (cmd->cmdsize < sizeof(struct load_command)) break;
        if (cmd->cmd == LC_SEGMENT_64) {
            const struct segment_command_64* seg = (const struct segment_command_64*)cmd;
            const struct section_64* sect =
                (const struct section_64*)((const char*)seg + sizeof(struct segment_command_64));
            for (uint32_t s = 0; s < seg->nsects; s++) {
                uintptr_t lo = (uintptr_t)g_m.slide + (uintptr_t)sect[s].addr;
                uintptr_t hi = lo + (uintptr_t)sect[s].size;
                if (strcmp(sect[s].sectname, "__cstring") == 0) { g_m.cstr_lo = lo; g_m.cstr_hi = hi; }
                else if (strcmp(sect[s].sectname, "__text") == 0) { g_m.text_lo = lo; g_m.text_hi = hi; }
            }
            if (strcmp(seg->segname, "__DATA_CONST") == 0 ||
                strcmp(seg->segname, "__DATA") == 0 ||
                strcmp(seg->segname, "__AUTH_CONST") == 0 ||
                strcmp(seg->segname, "__AUTH") == 0) {
                uintptr_t lo = (uintptr_t)g_m.slide + (uintptr_t)seg->vmaddr;
                uintptr_t hi = lo + (uintptr_t)seg->vmsize;
                g_m.data.push_back({lo, hi});
            }
        }
        cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
    }
    char buf[256];
    snprintf(buf, sizeof buf, "init_main: text=%lx-%lx cstr=%lx-%lx data=%zu",
             (unsigned long)g_m.text_lo, (unsigned long)g_m.text_hi,
             (unsigned long)g_m.cstr_lo, (unsigned long)g_m.cstr_hi, g_m.data.size());
    logline(buf);
    g_m.ok = g_m.text_lo && g_m.cstr_lo && !g_m.data.empty();
}

static uintptr_t find_cstr(const char* s) {
    if (!g_m.ok) return 0;
    size_t len = strlen(s);
    const unsigned char* p = (const unsigned char*)g_m.cstr_lo;
    const unsigned char* end = (const unsigned char*)g_m.cstr_hi;
    if ((size_t)(end - p) < len + 1) return 0;
    const unsigned char* limit = end - len - 1;
    while (p <= limit) {
        const unsigned char* q = (const unsigned char*)memchr(p, s[0], (size_t)(limit - p + 1));
        if (!q) break;
        if (memcmp(q, s, len) == 0 && q[len] == 0) {
            if (q == (const unsigned char*)g_m.cstr_lo || q[-1] == 0)
                return (uintptr_t)q;
        }
        p = q + 1;
    }
    return 0;
}

static uintptr_t find_reg(const char* name) {
    uintptr_t str = find_cstr(name);
    if (!str) return 0;
    uintptr_t target = strip_pac(str);
    for (auto& seg : g_m.data) {
        uintptr_t p = (seg.lo + 7) & ~7ULL;
        for (; p + 16 <= seg.hi; p += 8) {
            uintptr_t v = *(uintptr_t*)p;
            if (v == target || strip_pac(v) == target) {
                uintptr_t fn = strip_pac(*(uintptr_t*)(p + 8));
                if (fn >= g_m.text_lo && fn < g_m.text_hi) return fn;
            }
        }
    }
    return 0;
}

static inline bool is_bl(uint32_t i) { return (i & 0xFC000000) == 0x94000000; }
static inline bool is_b(uint32_t i)  { return (i & 0xFC000000) == 0x14000000; }
static inline uintptr_t bl_tgt(uintptr_t pc, uint32_t i) {
    int32_t imm = (int32_t)(i << 6) >> 6;
    return pc + (int64_t)imm * 4;
}

static void dump_bl(uintptr_t fn, const char* tag) {
    if (fn < g_m.text_lo || fn >= g_m.text_hi) return;
    uintptr_t lim = fn + (uintptr_t)800;
    if (lim > g_m.text_hi) lim = g_m.text_hi;
    logline(std::string("BL from ") + tag + " @" + std::to_string((unsigned long long)fn));
    for (uintptr_t pc = fn; pc + 4 <= lim; pc += 4) {
        uint32_t i = *(uint32_t*)pc;
        if (is_bl(i) || is_b(i)) {
            uintptr_t t = bl_tgt(pc, i);
            if (t >= g_m.text_lo && t < g_m.text_hi) {
                char b[80]; snprintf(b, sizeof b, "  -> %lx", (unsigned long)t); logline(b);
            }
        }
    }
}

static void scan_lua() {
    init_main();
    if (!g_m.ok) { logline("scan: main image not ready"); return; }

    uintptr_t s_pcall = find_cstr("pcall");
    uintptr_t s_collect = find_cstr("collectgarbage");
    uintptr_t s_loadstr = find_cstr("loadstring");
    uintptr_t s_lua = find_cstr("Lua 5.3");
    uintptr_t s_lua4 = find_cstr("Lua 5.4");
    char buf[400];
    snprintf(buf, sizeof buf, "scan: str pcall=%lx collect=%lx loadstr=%lx lua53=%lx lua54=%lx",
             (unsigned long)s_pcall, (unsigned long)s_collect, (unsigned long)s_loadstr,
             (unsigned long)s_lua, (unsigned long)s_lua4);
    logline(buf);

    uintptr_t fn_pcall = s_pcall ? find_reg("pcall") : 0;
    uintptr_t fn_collect = s_collect ? find_reg("collectgarbage") : 0;
    uintptr_t fn_loadstr = s_loadstr ? find_reg("loadstring") : 0;
    snprintf(buf, sizeof buf, "scan: fn luaB_pcall=%lx luaB_collectgarbage=%lx luaB_loadstring=%lx",
             (unsigned long)fn_pcall, (unsigned long)fn_collect, (unsigned long)fn_loadstr);
    logline(buf);

    if (fn_pcall) dump_bl(fn_pcall, "luaB_pcall");
    if (fn_collect) dump_bl(fn_collect, "luaB_collectgarbage");
    if (fn_loadstr) dump_bl(fn_loadstr, "luaB_loadstring");
}

// ---- Lua eval --------------------------------------------------------------

static void* lua_top(lua_State* L) { return *(void**)((char*)L + g_top_off); }
static void lua_set_top(lua_State* L, void* t) { *(void**)((char*)L + g_top_off) = t; }
static std::string read_tostring_top(lua_State* L) {
    void* top = lua_top(L);
    if (!top) return "";
    char* tv = (char*)top - 16;
    uint8_t tt = *(uint8_t*)(tv + 8);
    if ((tt & 0x0F) != 4) return "";
    void* ts = *(void**)tv;
    if (!ts) return "";
    char* c = (char*)ts + 32;
    size_t n = strnlen(c, 2048);
    return std::string(c, n);
}

static bool eval_ready() { return (orig_load || orig_loadx) && (orig_pcall || orig_pcallk); }

static int do_load(lua_State* L, const std::string& c) {
    if (orig_loadx) return orig_loadx(L, c.c_str(), c.size(), "=injected", nullptr);
    return orig_load(L, c.c_str(), c.size(), "=injected");
}
static int do_pcall(lua_State* L) {
    if (orig_pcallk) return orig_pcallk(L, 0, 1, 0, 0, nullptr);
    return orig_pcall(L, 0, 1, 0);
}

static void run_pending(lua_State* L) {
    if (g_pending.load() == 0 || !L || !eval_ready()) return;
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

    void* saved = lua_top(L);
    std::string wrapped =
        "local ok,res=pcall(function(...)\n" + job.code + "\nend)\n"
        "if not ok then return \"ERR:\"..tostring(res) end\n"
        "if res==nil then return \"OK:nil\" end\n"
        "return \"OK:\"..tostring(res)\n";
    std::string out;
    int r1 = do_load(L, wrapped);
    if (r1 != 0) {
        std::string e = read_tostring_top(L);
        if (e.empty()) e = "load failed";
        out = "{\"error\":" + jesc(e.c_str()) + "}";
    } else {
        int r2 = do_pcall(L);
        if (r2 != 0) {
            std::string e = read_tostring_top(L);
            if (e.empty()) e = "pcall failed";
            out = "{\"error\":" + jesc(e.c_str()) + "}";
        } else {
            std::string r = read_tostring_top(L);
            if (r.rfind("ERR:", 0) == 0) out = "{\"error\":" + jesc(r.c_str() + 4) + "}";
            else if (r.rfind("OK:", 0) == 0) out = "{\"result\":" + jesc(r.c_str() + 3) + "}";
            else out = "{\"result\":" + jesc(r.c_str()) + "}";
        }
    }
    lua_set_top(L, saved);
    { std::lock_guard<std::mutex> lk(g_result_mu); g_result_id = job.id; g_result = std::move(out); }
    g_in_eval = false;
}

static inline void remember_l(lua_State* L) {
    lua_State* e = nullptr;
    g_L.compare_exchange_strong(e, L);
}
static int hk_loadbuffer(lua_State* L, const char* b, size_t n, const char* nm) {
    remember_l(L); return orig_load(L, b, n, nm);
}
static int hk_loadbufferx(lua_State* L, const char* b, size_t n, const char* nm, const char* md) {
    remember_l(L); return orig_loadx(L, b, n, nm, md);
}
static int hk_pcall(lua_State* L, int a, int r, int e) {
    remember_l(L); run_pending(L); return orig_pcall(L, a, r, e);
}
static int hk_pcallk(lua_State* L, int a, int r, int e, intptr_t c, void* k) {
    remember_l(L); run_pending(L); return orig_pcallk(L, a, r, e, c, k);
}

// ---- JSON/HTTP -------------------------------------------------------------

static std::string unesc(const std::string& in, size_t pos) {
    std::string o;
    for (size_t i = pos; i < in.size(); ++i) {
        char c = in[i];
        if (c == '"') break;
        if (c == '\\' && i + 1 < in.size()) {
            char n = in[++i];
            switch (n) {
                case 'n': o += '\n'; break; case 'r': o += '\r'; break; case 't': o += '\t'; break;
                case '"': o += '"'; break; case '\\': o += '\\'; break; case '/': o += '/'; break;
                default: o += n;
            }
        } else o += c;
    }
    return o;
}
static std::string get_code(const std::string& b) {
    size_t p = b.find("\"code\"");
    if (p == std::string::npos) return "";
    p = b.find(':', p); if (p == std::string::npos) return "";
    p = b.find('"', p); if (p == std::string::npos) return "";
    return unesc(b, p + 1);
}
static const char* st_txt(int c) {
    switch (c) { case 200: return "OK"; case 204: return "No Content"; case 404: return "Not Found"; default: return "Error"; }
}
static void reply(int fd, int code, const std::string& body) {
    std::string r = "HTTP/1.1 " + std::to_string(code) + " " + st_txt(code) + "\r\n"
        "Content-Type: application/json\r\nAccess-Control-Allow-Origin: *\r\n"
        "Access-Control-Allow-Headers: Content-Type\r\nAccess-Control-Allow-Methods: POST, GET, OPTIONS\r\n"
        "Content-Length: " + std::to_string(body.size()) + "\r\nConnection: close\r\n\r\n" + body;
    send(fd, r.data(), r.size(), 0);
}
static void handle_eval(int fd, const std::string& code) {
    std::lock_guard<std::mutex> rk(g_req_mu);
    if (!eval_ready()) { reply(fd, 200, "{\"error\":\"no lua hook\"}"); return; }
    if (!g_L.load()) { reply(fd, 200, "{\"error\":\"no lua state yet\"}"); return; }
    uint64_t id = g_next_id.fetch_add(1);
    { std::lock_guard<std::mutex> lk(g_queue_mu); g_queue.push_back(Job{id, code}); g_pending.store(g_queue.size()); }
    auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(kEvalTimeoutSec);
    while (std::chrono::steady_clock::now() < dl) {
        std::string res; bool f = false;
        { std::lock_guard<std::mutex> lk(g_result_mu);
          if (g_result_id == id) { res = std::move(g_result); g_result.clear(); f = true; } }
        if (f) { reply(fd, 200, res); return; }
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
    }
    { std::lock_guard<std::mutex> lk(g_queue_mu);
      for (auto it = g_queue.begin(); it != g_queue.end(); ++it)
          if (it->id == id) { g_queue.erase(it); break; }
      g_pending.store(g_queue.size()); }
    reply(fd, 200, "{\"error\":\"eval timeout\"}");
}
static void handle_client(int cfd) {
    int yes = 1; setsockopt(cfd, SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof yes);
    timeval tv{}; tv.tv_sec = 5; setsockopt(cfd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    std::string req; char buf[8192];
    while (req.find("\r\n\r\n") == std::string::npos) {
        if (req.size() > kMaxHeader) { close(cfd); return; }
        ssize_t n = recv(cfd, buf, sizeof(buf), 0);
        if (n <= 0) { close(cfd); return; }
        req.append(buf, (size_t)n);
    }
    size_t he = req.find("\r\n\r\n") + 4;
    std::string headers = req.substr(0, he);
    std::string body = req.substr(he);
    size_t cl = 0; std::string hl = headers; ascii_lower(hl);
    size_t cp = hl.find("content-length:");
    if (cp != std::string::npos) cl = (size_t)strtoull(hl.c_str() + cp + 15, nullptr, 10);
    while (body.size() < cl) {
        ssize_t n = recv(cfd, buf, sizeof(buf), 0);
        if (n <= 0) break;
        body.append(buf, (size_t)n);
    }
    std::string line = req.substr(0, req.find("\r\n"));
    bool p = line.rfind("POST ", 0) == 0;
    bool g = line.rfind("GET ", 0) == 0;
    bool o = line.rfind("OPTIONS ", 0) == 0;
    std::string path;
    { size_t a = line.find(' '); size_t b = (a == std::string::npos) ? std::string::npos : line.find(' ', a + 1);
      if (a != std::string::npos && b != std::string::npos) path = line.substr(a + 1, b - a - 1); }
    if (o) { reply(cfd, 204, ""); close(cfd); return; }
    if (g && path == "/status") {
        char sb[512];
        snprintf(sb, sizeof sb,
            "{\"luaState\":%s,\"evalReady\":%s,\"loadbuffer\":\"%p\",\"loadbufferx\":\"%p\","
            "\"pcall\":\"%p\",\"pcallk\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)orig_load, (void*)orig_loadx, (void*)orig_pcall, (void*)orig_pcallk);
        reply(cfd, 200, sb); close(cfd); return;
    }
    if (p && path == "/v1.0/lua") {
        std::string code = get_code(body);
        if (code.empty()) { reply(cfd, 200, "{\"error\":\"empty\"}"); close(cfd); return; }
        handle_eval(cfd, code); close(cfd); return;
    }
    reply(cfd, 404, "{\"error\":\"not found\"}"); close(cfd);
}
static void server_thread() {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    if (s < 0) { logline("socket fail"); return; }
    int yes = 1; setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes);
    sockaddr_in a{}; a.sin_family = AF_INET; a.sin_port = htons(kPort); a.sin_addr.s_addr = htonl(INADDR_ANY);
    if (bind(s, (sockaddr*)&a, sizeof a) != 0) { logline("bind fail"); close(s); return; }
    if (listen(s, 16) != 0) { logline("listen fail"); close(s); return; }
    logline("bind ok port 8765");
    for (;;) {
        int c = accept(s, nullptr, nullptr);
        if (c < 0) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
        try { std::thread([c] { handle_client(c); }).detach(); } catch (...) { close(c); }
    }
}

// ---- hooks install ---------------------------------------------------------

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
static void install_hk(const char* nm, void* tg, void* rp, void** ori) {
    if (!tg) { logline(std::string(nm) + " not found"); return; }
    if (!can_patch(tg)) { logline(std::string(nm) + " not patchable (TXM)"); return; }
    if (DobbyHook(tg, rp, ori) != 0) { logline(std::string(nm) + " DobbyHook failed"); *ori = nullptr; }
    else logline(std::string(nm) + " hooked");
}

static std::atomic<bool> g_server_started{false};
static std::atomic<bool> g_scan_done{false};

static void try_hooks() {
    void* l = dlsym(RTLD_DEFAULT, "luaL_loadbuffer");
    void* lx = dlsym(RTLD_DEFAULT, "luaL_loadbufferx");
    void* pc = dlsym(RTLD_DEFAULT, "lua_pcall");
    void* pck = dlsym(RTLD_DEFAULT, "lua_pcallk");
    if (l) install_hk("luaL_loadbuffer", l, (void*)hk_loadbuffer, (void**)&orig_load);
    if (lx) install_hk("luaL_loadbufferx", lx, (void*)hk_loadbufferx, (void**)&orig_loadx);
    if (pc) install_hk("lua_pcall", pc, (void*)hk_pcall, (void**)&orig_pcall);
    if (pck) install_hk("lua_pcallk", pck, (void*)hk_pcallk, (void**)&orig_pcallk);
    if (!g_scan_done.exchange(true)) scan_lua();
}

static void* init_thread(void*) {
    sleep(3);
    logline("late_init start");
    if (!g_server_started.exchange(true)) std::thread(server_thread).detach();
    for (int i = 0; i < 30; ++i) {
        if (!eval_ready()) try_hooks();
        if (eval_ready()) { logline("hooks ready"); break; }
        sleep(1);
    }
    return nullptr;
}

__attribute__((constructor))
static void luahost_init() {
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
