// luahook.cpp — patch_reg approach + disassembly to find raw lua_pcallk & luaL_loadbufferx
// LAN HTTP on 0.0.0.0:8765. Logs to Documents/luahook.log.

#include <dlfcn.h>
#include <mach-o/dyld.h>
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
#include <mutex>
#include <thread>
#include <atomic>
#include <deque>
#include <chrono>

extern "C" int DobbyHook(void* address, void* replace, void** origin);

using lua_State = void;
typedef int (*luaL_loadbufferx_t)(lua_State*, const char*, size_t, const char*, const char*);
typedef int (*lua_pcallk_t)(lua_State*, int, int, int, intptr_t, void*);
typedef int (*lua_CFunction_t)(lua_State*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;
static constexpr size_t kMaxBody = 1 << 20;
static constexpr int kEvalTimeoutSec = 5;

static std::atomic<lua_State*> g_L{nullptr};
static luaL_loadbufferx_t orig_loadx = nullptr;
static lua_pcallk_t orig_pcallk = nullptr;
static lua_CFunction_t orig_luaB_pcall = nullptr;
static lua_CFunction_t orig_luaB_load = nullptr;
static uintptr_t g_pcall_field_addr = 0;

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
static inline uintptr_t strip_pac(uintptr_t p) { return p & 0x0000FFFFFFFFFFFFULL; }

// ---- main image bounds ----------------------------------------------------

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
    snprintf(buf, sizeof buf, "main text=%lx-%lx cstr=%lx-%lx data_n=%zu",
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

static uintptr_t find_reg_field(const char* name, uintptr_t* out_fn = nullptr) {
    uintptr_t str = find_cstr(name);
    if (!str) return 0;
    uintptr_t target = strip_pac(str);
    for (auto& seg : g_data) {
        uintptr_t p = (seg.lo + 7) & ~7ULL;
        for (; p + 16 <= seg.hi; p += 8) {
            uintptr_t v = *(uintptr_t*)p;
            if (v == target || strip_pac(v) == target) {
                uintptr_t fn = strip_pac(*(uintptr_t*)(p + 8));
                if (fn >= g_text_lo && fn < g_text_hi) {
                    if (out_fn) *out_fn = fn;
                    return p + 8;  // address of func field
                }
            }
        }
    }
    return 0;
}

// ---- disassembly helpers -------------------------------------------------

static inline bool is_bl(uint32_t i) { return (i & 0xFC000000) == 0x94000000; }
static inline uintptr_t bl_tgt(uintptr_t pc, uint32_t i) {
    int32_t imm = (int32_t)(i << 6) >> 6;
    return pc + (int64_t)imm * 4;
}
static inline bool is_adrp(uint32_t i) { return (i & 0x9F000000) == 0x90000000; }
static inline int adrp_reg(uint32_t i) { return i & 0x1F; }

static uintptr_t find_pcallk_in_luaB_pcall(uintptr_t luaB_pcall) {
    if (luaB_pcall < g_text_lo || luaB_pcall >= g_text_hi) return 0;
    uintptr_t lim = luaB_pcall + (uintptr_t)200 * 4;
    if (lim > g_text_hi) lim = g_text_hi;
    for (uintptr_t pc = luaB_pcall; pc + 4 <= lim; pc += 4) {
        uint32_t insn = *(uint32_t*)pc;
        if (!is_bl(insn)) continue;
        // Check previous 4 instructions for adrp x5 (k function pointer arg)
        bool found_x5 = false;
        for (int k = 1; k <= 4; k++) {
            uintptr_t p2 = pc - (uintptr_t)k * 4;
            if (p2 < luaB_pcall) break;
            uint32_t i2 = *(uint32_t*)p2;
            if (is_adrp(i2) && adrp_reg(i2) == 5) { found_x5 = true; break; }
        }
        if (found_x5) {
            uintptr_t t = bl_tgt(pc, insn);
            if (t >= g_text_lo && t < g_text_hi) return t;
        }
    }
    return 0;
}

static int count_insns(uintptr_t fn, int cap) {
    int c = 0;
    for (uintptr_t p = fn; p < g_text_hi && c < cap; p += 4) {
        uint32_t i = *(uint32_t*)p;
        c++;
        if (i == 0xD65F03C0) break;  // RET
    }
    return c;
}

static uintptr_t find_loadx_in_luaB_load(uintptr_t luaB_load) {
    if (luaB_load < g_text_lo || luaB_load >= g_text_hi) return 0;
    uintptr_t lim = luaB_load + (uintptr_t)300 * 4;
    if (lim > g_text_hi) lim = g_text_hi;
    std::vector<std::pair<uintptr_t, int>> cands;
    for (uintptr_t pc = luaB_load; pc + 4 <= lim; pc += 4) {
        uint32_t insn = *(uint32_t*)pc;
        if (!is_bl(insn)) continue;
        uintptr_t t = bl_tgt(pc, insn);
        if (t < g_text_lo || t >= g_text_hi) continue;
        int sz = count_insns(t, 200);
        cands.push_back({t, sz});
    }
    logline("luaB_load BLs:");
    for (auto& p : cands) {
        char b[80]; snprintf(b, sizeof b, "  t=%lx size=%d", (unsigned long)p.first, p.second);
        logline(b);
    }
    // luaL_loadbufferx is a small wrapper (~15-40 insns). Pick the first target with size 15-80.
    for (auto& p : cands) {
        if (p.second >= 15 && p.second <= 80) return p.first;
    }
    return 0;
}

// ---- hooks ---------------------------------------------------------------

static inline void remember_l(lua_State* L) {
    lua_State* e = nullptr;
    g_L.compare_exchange_strong(e, L);
}
static int hk_pcallk(lua_State* L, int a, int r, int e, intptr_t c, void* k);
static int hk_loadx(lua_State* L, const char* b, size_t n, const char* nm, const char* md);

static void run_pending_eval(lua_State* L);

static int hk_loadx(lua_State* L, const char* b, size_t n, const char* nm, const char* md) {
    remember_l(L);
    return orig_loadx(L, b, n, nm, md);
}
static int hk_pcallk(lua_State* L, int a, int r, int e, intptr_t c, void* k) {
    remember_l(L);
    run_pending_eval(L);
    return orig_pcallk(L, a, r, e, c, k);
}

// ---- eval ---------------------------------------------------------------

static std::string read_top_string(lua_State* L) {
    // lua_State top offset 16 on 64-bit Lua 5.3/5.4; fallback 24 if empty
    for (int top_off : {16, 24}) {
        void* top = *(void**)((char*)L + top_off);
        if (!top) continue;
        char* tv = (char*)top - 16;
        uint8_t tt = *(uint8_t*)(tv + 8);
        uint8_t tt_clean = tt & 0x0F;
        if (tt_clean != 4) continue;  // not LUA_TSTRING
        void* ts = *(void**)tv;
        if (!ts) continue;
        for (int str_off : {24, 32}) {
            char* c = (char*)ts + str_off;
            // sanity: printable ASCII
            bool ok = true;
            size_t n = 0;
            for (size_t i = 0; i < 256; i++) {
                unsigned char ch = (unsigned char)c[i];
                if (ch == 0) { n = i; break; }
                if (ch < 0x20 && ch != '\n' && ch != '\r' && ch != '\t') { ok = false; break; }
            }
            if (ok && n > 0) return std::string(c, n);
        }
    }
    return "";
}

static bool eval_ready() { return orig_loadx && orig_pcallk; }

static void run_pending_eval(lua_State* L) {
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

    // Wrap the code in a function so `return X` works cleanly
    std::string wrapped =
        "local _f=function(...)\n" + job.code + "\nend\n"
        "local _ok,_r=pcall(_f)\n"
        "if _ok then\n"
        "  if _r==nil then return \"OK:nil\" end\n"
        "  return \"OK:\"..tostring(_r)\n"
        "else\n"
        "  return \"ERR:\"..tostring(_r)\n"
        "end";

    std::string out;
    int r1 = orig_loadx(L, wrapped.c_str(), wrapped.size(), "=injected", nullptr);
    if (r1 != 0) {
        std::string err = read_top_string(L);
        if (err.empty()) err = "load failed";
        out = "{\"error\":" + jesc(err.c_str()) + "}";
    } else {
        int r2 = orig_pcallk(L, 0, 1, 0, 0, nullptr);
        if (r2 != 0) {
            std::string err = read_top_string(L);
            if (err.empty()) err = "pcall failed";
            out = "{\"error\":" + jesc(err.c_str()) + "}";
        } else {
            std::string r = read_top_string(L);
            if (r.rfind("ERR:", 0) == 0) out = "{\"error\":" + jesc(r.c_str() + 4) + "}";
            else if (r.rfind("OK:", 0) == 0) out = "{\"result\":" + jesc(r.c_str() + 3) + "}";
            else out = "{\"result\":" + jesc(r.c_str()) + "}";
        }
    }
    {
        std::lock_guard<std::mutex> lk(g_result_mu);
        g_result_id = job.id;
        g_result = std::move(out);
    }
    g_in_eval = false;
}

// ---- JSON / HTTP --------------------------------------------------------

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
            "{\"luaState\":%s,\"evalReady\":%s,\"loadx\":\"%p\",\"pcallk\":\"%p\",\"luaB_pcall\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)orig_loadx, (void*)orig_pcallk, (void*)orig_luaB_pcall);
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

// ---- setup --------------------------------------------------------------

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
    if (!tg) { logline(std::string(nm) + " null target"); return; }
    if (!can_patch(tg)) { logline(std::string(nm) + " not patchable"); return; }
    if (DobbyHook(tg, rp, ori) != 0) { logline(std::string(nm) + " DobbyHook failed"); *ori = nullptr; }
    else logline(std::string(nm) + " hooked");
}

static void try_setup() {
    init_main();
    if (!g_text_lo) return;

    uintptr_t pcall_fn = 0;
    uintptr_t pcall_field = find_reg_field("pcall", &pcall_fn);
    if (!pcall_field) { logline("pcall not found in reg table"); return; }
    g_pcall_field_addr = pcall_field;

    uintptr_t load_fn = 0;
    uintptr_t load_field = find_reg_field("load", &load_fn);
    char buf[200];
    snprintf(buf, sizeof buf, "reg pcall_fn=%lx load_fn=%lx",
             (unsigned long)pcall_fn, (unsigned long)load_fn);
    logline(buf);

    // Find raw lua_pcallk by disassembling luaB_pcall
    uintptr_t pcallk_addr = find_pcallk_in_luaB_pcall(pcall_fn);
    snprintf(buf, sizeof buf, "disasm lua_pcallk=%lx", (unsigned long)pcallk_addr);
    logline(buf);

    // Find raw luaL_loadbufferx by disassembling luaB_load
    uintptr_t loadx_addr = find_loadx_in_luaB_load(load_fn);
    snprintf(buf, sizeof buf, "disasm luaL_loadbufferx=%lx", (unsigned long)loadx_addr);
    logline(buf);

    if (pcallk_addr && !orig_pcallk) {
        install_hk("lua_pcallk", (void*)pcallk_addr, (void*)hk_pcallk, (void**)&orig_pcallk);
        orig_luaB_pcall = (lua_CFunction_t)pcall_fn;
    }
    if (loadx_addr && !orig_loadx) {
        install_hk("luaL_loadbufferx", (void*)loadx_addr, (void*)hk_loadx, (void**)&orig_loadx);
        orig_luaB_load = (lua_CFunction_t)load_fn;
    }

    if (eval_ready()) logline("eval ready");
}

static void* init_thread(void*) {
    sleep(3);
    logline("late_init start");
    std::thread(server_thread).detach();
    for (int i = 0; i < 30; ++i) {
        if (!eval_ready()) try_setup();
        if (eval_ready()) { logline("setup complete"); break; }
        sleep(1);
    }
    return nullptr;
}

__attribute__((constructor))
static void luahook_ctor() {
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
