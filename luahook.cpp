// luahook.cpp — iOS dylib: local Lua host for PUBG Mobile
// Resolution: cstring/data xref scan (binary has no exported Lua symbols, confirmed).
// Hooking: DobbyHook inline/trampoline on the resolved code address, NOT a reg-table
// pointer swap. A table overwrite only changes what a FUTURE global lookup returns;
// luaopen_base already ran at process start and most scripts do
// `local pcall, type = pcall, type` once and reuse the upvalue forever, so a table
// swap never reaches those callers. An inline hook patches the function's own code,
// so every caller hits it regardless of how they got the pointer.
// HTTP 0.0.0.0:8765. Logs to Documents/luahook.log.

#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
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
#include <mutex>
#include <thread>
#include <atomic>
#include <deque>
#include <chrono>

extern "C" int DobbyHook(void* address, void* replace, void** origin);

using lua_State = void;
typedef int (*lua_CFunction_t)(lua_State*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;
static constexpr size_t kMaxBody = 1 << 20;
static constexpr int kEvalTimeoutSec = 5;

// Unverified on this build: taken from stock Lua 5.3/5.4 64-bit struct layout,
// not confirmed against PUBG Mobile's actual lua_State. If eval silently corrupts
// the stack or crashes, this is the first thing to re-derive from ReClass against
// a live lua_State pointer (g_L, logged in /status) rather than trust as given.
static constexpr size_t OFF_TOP = 16;   // lua_State.top
static constexpr size_t OFF_CI  = 32;   // lua_State.ci

static std::atomic<lua_State*> g_L{nullptr};
static lua_CFunction_t g_orig_pcall = nullptr;
static lua_CFunction_t g_orig_type  = nullptr;
static lua_CFunction_t g_orig_tostring = nullptr;
static lua_CFunction_t g_orig_load  = nullptr;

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
    o += "\"";
    return o;
}

static inline uintptr_t strip_pac(uintptr_t p) { return p & 0x0000FFFFFFFFFFFFULL; }

// ---- main image bounds ----
static uintptr_t g_text_lo = 0, g_text_hi = 0;
static uintptr_t g_cstr_lo = 0, g_cstr_hi = 0;
struct SegR { uintptr_t lo, hi; };
static std::vector<SegR> g_data;

static void init_main() {
    if (g_text_lo) return;
    const struct mach_header* hdr = _dyld_get_image_header(0);
    if (!hdr) return;
    const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
    if (mh->magic != MH_MAGIC_64) return;
    intptr_t slide = _dyld_get_image_vmaddr_slide(0);
    const struct load_command* cmd =
        (const struct load_command*)((const char*)hdr + sizeof(struct mach_header_64));
    for (uint32_t c = 0; c < mh->ncmds; c++) {
        if (cmd->cmdsize < sizeof(struct load_command)) break;
        if (cmd->cmd == LC_SEGMENT_64) {
            const struct segment_command_64* seg = (const struct segment_command_64*)cmd;
            const struct section_64* sect =
                (const struct section_64*)((const char*)seg + sizeof(struct segment_command_64));
            for (uint32_t s = 0; s < seg->nsects; s++) {
                uintptr_t lo = (uintptr_t)slide + (uintptr_t)sect[s].addr;
                uintptr_t hi = lo + (uintptr_t)sect[s].size;
                if (strcmp(sect[s].sectname, "__cstring") == 0) { g_cstr_lo = lo; g_cstr_hi = hi; }
                else if (strcmp(sect[s].sectname, "__text") == 0) { g_text_lo = lo; g_text_hi = hi; }
            }
            if (strcmp(seg->segname, "__DATA_CONST") == 0 || strcmp(seg->segname, "__DATA") == 0 ||
                strcmp(seg->segname, "__AUTH_CONST") == 0 || strcmp(seg->segname, "__AUTH") == 0) {
                uintptr_t lo = (uintptr_t)slide + (uintptr_t)seg->vmaddr;
                g_data.push_back({lo, lo + (uintptr_t)seg->vmsize});
            }
        }
        cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
    }
    char buf[200];
    snprintf(buf, sizeof buf, "main text=%lx-%lx cstr=%lx-%lx data=%zu",
             (unsigned long)g_text_lo, (unsigned long)g_text_hi,
             (unsigned long)g_cstr_lo, (unsigned long)g_cstr_hi, g_data.size());
    logline(buf);
}

static uintptr_t find_cstr(const char* s) {
    if (!g_cstr_lo) return 0;
    size_t len = strlen(s);
    const unsigned char* p = (const unsigned char*)g_cstr_lo;
    const unsigned char* end = (const unsigned char*)g_cstr_hi;
    if ((size_t)(end - p) < len + 1) return 0;
    const unsigned char* limit = end - len - 1;
    while (p <= limit) {
        const unsigned char* q = (const unsigned char*)memchr(p, s[0], (size_t)(limit - p + 1));
        if (!q) break;
        if (memcmp(q, s, len) == 0 && q[len] == 0) {
            if (q == (const unsigned char*)g_cstr_lo || q[-1] == 0) return (uintptr_t)q;
        }
        p = q + 1;
    }
    return 0;
}

// Finds the {name_cstr_ptr, function_ptr} pair in a luaL_Reg-style static array and
// returns the FUNCTION ADDRESS (in __text), not the array slot. The array slot is
// only read once at VM startup (see file header) so it is not a hookable location.
static uintptr_t find_reg_fn(const char* name) {
    uintptr_t str = find_cstr(name);
    if (!str) return 0;
    uintptr_t target = strip_pac(str);
    for (auto& seg : g_data) {
        uintptr_t p = (seg.lo + 7) & ~7ULL;
        for (; p + 16 <= seg.hi; p += 8) {
            uintptr_t v = *(uintptr_t*)p;
            if (v == target || strip_pac(v) == target) {
                uintptr_t fn = strip_pac(*(uintptr_t*)(p + 8));
                if (fn >= g_text_lo && fn < g_text_hi) return fn;
            }
        }
    }
    return 0;
}

// ---- TValue / TString ----

struct LuaTV { uint64_t val; uint64_t tt; };

static void* get_top(lua_State* L) { return *(void**)((char*)L + OFF_TOP); }
static void set_top(lua_State* L, void* t) { *(void**)((char*)L + OFF_TOP) = t; }

static void push_lstring(lua_State* L, const char* s, size_t len) {
    char* ts = (char*)malloc(24 + len + 1);
    if (!ts) return;
    memset(ts, 0, 24);
    ts[8] = 20;                                  // tt = LUA_VLNGSTR
    ts[9] = 0;                                   // marked = white
    *(uint64_t*)(ts + 16) = (uint64_t)len;       // u.lnglen
    memcpy(ts + 24, s, len);
    ts[24 + len] = 0;
    void* top = get_top(L);
    LuaTV* tv = (LuaTV*)top;
    tv->val = (uint64_t)(uintptr_t)ts;
    tv->tt = 20;
    set_top(L, (char*)top + 16);
}

static void push_nil(lua_State* L) {
    void* top = get_top(L);
    ((LuaTV*)top)->val = 0;
    ((LuaTV*)top)->tt = 0;
    set_top(L, (char*)top + 16);
}

static void push_light_cfunc(lua_State* L, void* fn) {
    void* top = get_top(L);
    ((LuaTV*)top)->val = (uint64_t)(uintptr_t)fn;
    ((LuaTV*)top)->tt = 22;                      // LUA_TLCF
    set_top(L, (char*)top + 16);
}

static void push_copy(lua_State* L, const LuaTV* tv) {
    void* top = get_top(L);
    *(LuaTV*)top = *tv;
    set_top(L, (char*)top + 16);
}

static bool tv_is_str(const LuaTV* tv) { return ((uint8_t)(tv->tt & 0xFF) & 0x0F) == 4; }
static bool tv_is_fn(const LuaTV* tv)  { return ((uint8_t)(tv->tt & 0xFF) & 0x0F) == 6; }
static bool tv_is_bool(const LuaTV* tv){ return ((uint8_t)(tv->tt & 0xFF) & 0x0F) == 1; }

static std::string tv_str(const LuaTV* tv) {
    if (!tv_is_str(tv) || !tv->val) return "";
    char* c = (char*)(uintptr_t)tv->val + 24;
    size_t n = strnlen(c, 4096);
    return std::string(c, n);
}

// ---- eval ----
// Unverified in-game: this reuses the currently-executing call's own CallInfo frame
// to splice in a nested pcall(load(code), ...) rather than going through a fresh
// luaD_precall, on the assumption that's safe for this Lua build. Confirm via a
// real /v1.0/lua round trip; if results come back corrupted or the game crashes
// specifically while a request is queued, this is the function to re-check first,
// not the hook mechanism below.

static void run_pending_eval(lua_State* L) {
    if (g_pending.load() == 0 || !L) return;
    if (!g_orig_pcall || !g_orig_load) return;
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

    std::string wrapped =
        "local _ok,_r = pcall(function(...)\n" + job.code + "\nend)\n"
        "if _ok then return \"OK:\"..tostring(_r) else return \"ERR:\"..tostring(_r) end";

    void* ci = *(void**)((char*)L + OFF_CI);
    void* ci_func = ci ? *(void**)ci : nullptr;
    void* saved_top = get_top(L);

    size_t arg_bytes = 0;
    char* arg_buf = nullptr;
    if (ci_func && saved_top > (char*)ci_func + 16) {
        arg_bytes = (size_t)((char*)saved_top - ((char*)ci_func + 16));
        arg_buf = (char*)malloc(arg_bytes);
        if (arg_buf) memcpy(arg_buf, (char*)ci_func + 16, arg_bytes);
    }

    set_top(L, ci_func ? (char*)ci_func + 16 : (char*)saved_top);

    // luaB_pcall(luaB_load, code, name, mode, env)
    push_light_cfunc(L, (void*)g_orig_load);
    push_lstring(L, wrapped.c_str(), wrapped.size());
    push_lstring(L, "=injected", 9);
    push_lstring(L, "t", 1);
    push_nil(L);

    std::string out;
    int r1 = g_orig_pcall(L);
    void* top1 = get_top(L);

    if (r1 >= 2) {
        LuaTV* tv_true  = (LuaTV*)((char*)top1 - 32);
        LuaTV* tv_chunk = (LuaTV*)((char*)top1 - 16);
        bool ok = tv_is_bool(tv_true) && tv_true->val != 0;
        if (ok && tv_is_fn(tv_chunk)) {
            LuaTV cpy = *tv_chunk;
            set_top(L, (char*)top1 - 32);
            push_copy(L, &cpy);

            int r2 = g_orig_pcall(L);
            void* top2 = get_top(L);
            if (r2 >= 2) {
                LuaTV* t2_true = (LuaTV*)((char*)top2 - 32);
                LuaTV* t2_res  = (LuaTV*)((char*)top2 - 16);
                bool ok2 = tv_is_bool(t2_true) && t2_true->val != 0;
                std::string s = tv_str(t2_res);
                if (ok2) {
                    if (s.rfind("OK:", 0) == 0) out = "{\"result\":" + jesc(s.c_str() + 3) + "}";
                    else if (s.rfind("ERR:", 0) == 0) out = "{\"error\":" + jesc(s.c_str() + 4) + "}";
                    else out = "{\"result\":" + jesc(s.c_str()) + "}";
                } else {
                    out = s.empty() ? "{\"error\":\"runtime error (non-string)\"}"
                                    : "{\"error\":" + jesc(s.c_str()) + "}";
                }
            } else if (r2 == 1) {
                out = "{\"result\":\"\"}";
            } else {
                out = "{\"error\":\"pcall2 r=" + std::to_string(r2) + "\"}";
            }
        } else {
            std::string s = tv_str(tv_chunk);
            out = s.empty() ? "{\"error\":\"load failed (non-string)\"}"
                            : "{\"error\":" + jesc(s.c_str()) + "}";
        }
    } else {
        out = "{\"error\":\"pcall1 r=" + std::to_string(r1) + "\"}";
    }

    set_top(L, ci_func ? (char*)ci_func + 16 : (char*)saved_top);

    if (arg_buf && ci_func) {
        memcpy((char*)ci_func + 16, arg_buf, arg_bytes);
        set_top(L, (char*)ci_func + 16 + arg_bytes);
        free(arg_buf);
    }

    { std::lock_guard<std::mutex> lk(g_result_mu); g_result_id = job.id; g_result = std::move(out); }
    g_in_eval = false;
}

// ---- hooks ----
// Each hk_* runs first, then falls through to the ORIGINAL function via the
// trampoline Dobby handed back in g_orig_*. That trampoline is unaffected by our
// own patch, so calling it here (both as the fallthrough and, for pcall/load,
// as the implementation driving run_pending_eval above) cannot recurse into hk_*.

static int hk_pcall(lua_State* L) {
    lua_State* e = nullptr; g_L.compare_exchange_strong(e, L);
    run_pending_eval(L);
    return g_orig_pcall(L);
}
static int hk_type(lua_State* L) {
    lua_State* e = nullptr; g_L.compare_exchange_strong(e, L);
    run_pending_eval(L);
    return g_orig_type(L);
}
static int hk_tostring(lua_State* L) {
    lua_State* e = nullptr; g_L.compare_exchange_strong(e, L);
    run_pending_eval(L);
    return g_orig_tostring(L);
}
static int hk_load(lua_State* L) {
    lua_State* e = nullptr; g_L.compare_exchange_strong(e, L);
    run_pending_eval(L);
    return g_orig_load(L);
}

// ---- HTTP ----

static void ascii_lower(std::string& s) {
    for (size_t i = 0; i < s.size(); ++i)
        if (s[i] >= 'A' && s[i] <= 'Z') s[i] = (char)(s[i] - 'A' + 'a');
}
static std::string unesc(const std::string& in, size_t pos) {
    std::string o;
    for (size_t i = pos; i < in.size(); ++i) {
        char c = in[i];
        if (c == '"') break;
        if (c == '\\' && i + 1 < in.size()) {
            char n = in[++i];
            switch (n) {
                case 'n': o += '\n'; break; case 'r': o += '\r'; break;
                case 't': o += '\t'; break; case '"': o += '"'; break;
                case '\\': o += '\\'; break; case '/': o += '/'; break;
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
static void reply(int fd, int code, const std::string& body) {
    std::string r = "HTTP/1.1 " + std::to_string(code) + " OK\r\n"
        "Content-Type: application/json\r\nAccess-Control-Allow-Origin: *\r\n"
        "Access-Control-Allow-Headers: Content-Type\r\nAccess-Control-Allow-Methods: POST, GET, OPTIONS\r\n"
        "Content-Length: " + std::to_string(body.size()) + "\r\nConnection: close\r\n\r\n" + body;
    send(fd, r.data(), r.size(), 0);
}
static bool eval_ready() { return g_orig_pcall && g_orig_load; }

static void handle_eval(int fd, const std::string& code) {
    std::lock_guard<std::mutex> rk(g_req_mu);
    if (!eval_ready()) { reply(fd, 200, "{\"error\":\"no pcall/load\"}"); return; }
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
            "{\"luaState\":%s,\"evalReady\":%s,\"pcall\":\"%p\",\"type\":\"%p\","
            "\"tostring\":\"%p\",\"load\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)g_orig_pcall, (void*)g_orig_type, (void*)g_orig_tostring, (void*)g_orig_load);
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
    if (s < 0) return;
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

// ---- setup ----

static void hook_one(const char* name, void* replace, lua_CFunction_t* out_orig) {
    uintptr_t fn = find_reg_fn(name);
    if (!fn) { logline(std::string("resolve ") + name + " failed, not found via xref scan"); return; }
    void* orig = nullptr;
    int rc = DobbyHook((void*)fn, replace, &orig);
    if (rc != 0 || !orig) {
        char b[160];
        snprintf(b, sizeof b, "DobbyHook %s failed rc=%d fn=%lx", name, rc, (unsigned long)fn);
        logline(b);
        return;
    }
    *out_orig = (lua_CFunction_t)orig;
    char b[160];
    snprintf(b, sizeof b, "hook %s fn=%lx trampoline=%p", name, (unsigned long)fn, orig);
    logline(b);
}

static void try_setup() {
    init_main();
    if (!g_text_lo) return;
    if (!g_orig_pcall)     hook_one("pcall",     (void*)hk_pcall,     &g_orig_pcall);
    if (!g_orig_type)      hook_one("type",      (void*)hk_type,      &g_orig_type);
    if (!g_orig_tostring)  hook_one("tostring",  (void*)hk_tostring,  &g_orig_tostring);
    if (!g_orig_load)      hook_one("load",      (void*)hk_load,      &g_orig_load);
    if (eval_ready()) logline("eval ready");
}

static void* init_thread(void*) {
    sleep(3);
    logline("late_init start");
    std::thread(server_thread).detach();
    for (int i = 0; i < 30; ++i) {
        if (!eval_ready()) try_setup();
        if (eval_ready()) break;
        sleep(1);
    }
    return nullptr;
}

__attribute__((constructor))
static void luahook_ctor() {
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
