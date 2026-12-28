// luahook.cpp — safe version. Hooks luaB_pcall directly (find_reg). No BL target guessing.
// Uses careful nlist scan for API functions (lua_pcallk, luaL_loadbufferx, lua_tolstring).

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
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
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
typedef const char* (*lua_tolstring_t)(lua_State*, int, size_t*);
typedef void (*lua_settop_t)(lua_State*, int);
typedef int (*lua_gettop_t)(lua_State*);
typedef int (*luaB_fn_t)(lua_State*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;

static std::atomic<lua_State*> g_L{nullptr};
static luaL_loadbuffer_t  orig_load  = nullptr;
static luaL_loadbufferx_t orig_loadx = nullptr;
static lua_pcall_t        orig_pcall = nullptr;
static lua_pcallk_t       orig_pcallk = nullptr;
static lua_tolstring_t    fp_tolstring = nullptr;
static lua_settop_t       fp_settop = nullptr;
static lua_gettop_t       fp_gettop = nullptr;

struct Job { uint64_t id; std::string code; };
static std::mutex g_queue_mu, g_result_mu, g_req_mu;
static std::deque<Job> g_queue;
static std::atomic<size_t> g_pending{0};
static std::atomic<uint64_t> g_next_id{1};
static uint64_t g_result_id = 0;
static std::string g_result;
static std::atomic<bool> g_in_eval{false};

// ============ log ============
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

// ============ find_reg (same as working original) ============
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
    if (!hdr) return;
    const struct mach_header_64* mh = (const struct mach_header_64*)hdr;
    if (mh->magic != MH_MAGIC_64) return;
    g_m.slide = _dyld_get_image_vmaddr_slide(0);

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

// ============ careful nlist scan (image 0 only, with bounds checks) ============
static void* nlist_image0(const char* name) {
    const struct mach_header_64* hdr = (const struct mach_header_64*)_dyld_get_image_header(0);
    if (!hdr || hdr->magic != MH_MAGIC_64) return nullptr;
    if (hdr->ncmds > 10000) return nullptr;
    intptr_t slide = _dyld_get_image_vmaddr_slide(0);

    const struct load_command* lc = (const struct load_command*)(hdr + 1);
    struct symtab_command* symtab = nullptr;
    const struct segment_command_64* linkedit = nullptr;
    for (uint32_t i = 0; i < hdr->ncmds; i++) {
        if (lc->cmdsize < sizeof(struct load_command) || lc->cmdsize > 100000) return nullptr;
        if (lc->cmd == LC_SYMTAB) symtab = (struct symtab_command*)lc;
        else if (lc->cmd == LC_SEGMENT_64) {
            const struct segment_command_64* seg = (const struct segment_command_64*)lc;
            if (strcmp(seg->segname, "__LINKEDIT") == 0) linkedit = seg;
        }
        lc = (const struct load_command*)((const char*)lc + lc->cmdsize);
    }
    if (!symtab || !linkedit) return nullptr;
    if (!symtab->nsyms || symtab->nsyms > 100000) return nullptr;
    if (symtab->symoff < linkedit->fileoff || symtab->stroff < linkedit->fileoff) return nullptr;

    const char* lb = (const char*)(linkedit->vmaddr + slide);
    uintptr_t nlist_addr = (uintptr_t)lb + (symtab->symoff - linkedit->fileoff);
    uintptr_t strtab_addr = (uintptr_t)lb + (symtab->stroff - linkedit->fileoff);
    uintptr_t linkedit_end = (uintptr_t)(linkedit->vmaddr + slide) + linkedit->vmsize;

    // bounds: nlist array fits in linkedit
    if (nlist_addr + (uintptr_t)symtab->nsyms * sizeof(struct nlist_64) > linkedit_end) return nullptr;
    if (strtab_addr >= linkedit_end) return nullptr;

    const struct nlist_64* nl = (const struct nlist_64*)nlist_addr;
    const char* strtab = (const char*)strtab_addr;
    size_t strtab_size = linkedit_end - strtab_addr;

    for (uint32_t i = 0; i < symtab->nsyms; i++) {
        if (nl[i].n_type & N_STAB) continue;
        if (!nl[i].n_un.n_strx || nl[i].n_un.n_strx >= strtab_size) continue;
        const char* s = strtab + nl[i].n_un.n_strx;
        if (!s[0]) continue;
        const char* cmp = (s[0] == '_') ? s + 1 : s;
        if (strcmp(cmp, name) == 0 && nl[i].n_value) {
            return (void*)(nl[i].n_value + slide);
        }
    }
    return nullptr;
}

static void* find_api(const char* name) {
    void* p = dlsym(RTLD_DEFAULT, name);
    if (p) return p;
    return nlist_image0(name);
}

// ============ eval ============
static bool eval_ready() {
    return (orig_load || orig_loadx) && (orig_pcall || orig_pcallk);
}

static int do_load(lua_State* L, const std::string& c) {
    if (orig_loadx) return orig_loadx(L, c.c_str(), c.size(), "=injected", nullptr);
    return orig_load(L, c.c_str(), c.size(), "=injected");
}
static int do_pcall(lua_State* L) {
    if (orig_pcallk) return orig_pcallk(L, 0, 1, 0, 0, nullptr);
    return orig_pcall(L, 0, 1, 0);
}

static void run_pending(lua_State* L) {
    if (g_pending.load() == 0 || !L || !eval_ready() || !fp_tolstring || !fp_settop) return;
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

    std::string wrapper =
        "_G.__rb_out = nil\n"
        "local ok, res = pcall(function(...)\n"
        + job.code + "\nend)\n"
        "if not ok then _G.__rb_out = 'ERR:' .. tostring(res)\n"
        "elseif res == nil then _G.__rb_out = 'OK:nil'\n"
        "else _G.__rb_out = 'OK:' .. tostring(res) end\n";

    int r1 = do_load(L, wrapper);
    if (r1 != 0) {
        std::string out = "{\"error\":\"load failed\"}";
        { std::lock_guard<std::mutex> lk(g_result_mu); g_result_id = job.id; g_result = out; }
        g_in_eval = false;
        return;
    }
    do_pcall(L);

    int r2 = do_load(L, "return tostring(_G.__rb_out or '')");
    std::string out;
    if (r2 == 0) {
        do_pcall(L);
        size_t n = 0;
        const char* r = fp_tolstring(L, -1, &n);
        if (r && n) {
            std::string raw(r, n);
            if (raw.rfind("ERR:", 0) == 0)
                out = "{\"error\":" + jesc(raw.c_str() + 4) + "}";
            else if (raw.rfind("OK:", 0) == 0)
                out = "{\"result\":" + jesc(raw.c_str() + 3) + "}";
            else
                out = "{\"result\":" + jesc(raw.c_str()) + "}";
        }
        fp_settop(L, -2);
    }
    if (out.empty()) out = "{\"error\":\"no result\"}";
    { std::lock_guard<std::mutex> lk(g_result_mu); g_result_id = job.id; g_result = std::move(out); }
    g_in_eval = false;
}

static inline void remember_l(lua_State* L) {
    lua_State* e = nullptr;
    g_L.compare_exchange_strong(e, L);
}

// Hook luaB_pcall directly (safe — proper function, not a BL target)
static luaB_fn_t orig_luaB_pcall = nullptr;
static int hk_luaB_pcall(lua_State* L) {
    remember_l(L);
    run_pending(L);
    return orig_luaB_pcall(L);
}

static luaB_fn_t orig_luaB_load = nullptr;
static int hk_luaB_load(lua_State* L) {
    remember_l(L);
    return orig_luaB_load(L);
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

// ============ HTTP ============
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
    auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(5);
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
    { size_t a = line.find(' ');
      size_t b = (a == std::string::npos) ? std::string::npos : line.find(' ', a + 1);
      if (a != std::string::npos && b != std::string::npos) path = line.substr(a + 1, b - a - 1); }
    if (o) { reply(cfd, 204, ""); close(cfd); return; }
    if (g && path == "/status") {
        char sb[512];
        snprintf(sb, sizeof sb,
            "{\"luaState\":%s,\"evalReady\":%s,\"loadbufferx\":\"%p\","
            "\"pcallk\":\"%p\",\"luaB_pcall\":\"%p\",\"tolstring\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)orig_loadx, (void*)orig_pcallk,
            (void*)orig_luaB_pcall, (void*)fp_tolstring);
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

// ============ hooks install ============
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
    if (!can_patch(tg)) { logline(std::string(nm) + " not patchable"); return; }
    int rc = DobbyHook(tg, rp, ori);
    char b[160];
    snprintf(b, sizeof b, "%s hook rc=%d target=%p", nm, rc, tg);
    logline(b);
    if (rc != 0) *ori = nullptr;
}

static void try_api_symbols() {
    // Find API functions via nlist
    if (!orig_loadx) {
        void* p = find_api("luaL_loadbufferx");
        if (p) { orig_loadx = (luaL_loadbufferx_t)p; logline("api luaL_loadbufferx found"); }
    }
    if (!orig_load) {
        void* p = find_api("luaL_loadbuffer");
        if (p) { orig_load = (luaL_loadbuffer_t)p; logline("api luaL_loadbuffer found"); }
    }
    if (!orig_pcallk) {
        void* p = find_api("lua_pcallk");
        if (p) { orig_pcallk = (lua_pcallk_t)p; logline("api lua_pcallk found"); }
    }
    if (!orig_pcall) {
        void* p = find_api("lua_pcall");
        if (p) { orig_pcall = (lua_pcall_t)p; logline("api lua_pcall found"); }
    }
    if (!fp_tolstring) {
        void* p = find_api("lua_tolstring");
        if (p) { fp_tolstring = (lua_tolstring_t)p; logline("api lua_tolstring found"); }
    }
    if (!fp_settop) {
        void* p = find_api("lua_settop");
        if (p) { fp_settop = (lua_settop_t)p; logline("api lua_settop found"); }
    }
    if (!fp_gettop) {
        void* p = find_api("lua_gettop");
        if (p) { fp_gettop = (lua_gettop_t)p; logline("api lua_gettop found"); }
    }
}

static void try_hook_luaB() {
    // Hook luaB_pcall directly (proper function via find_reg)
    if (!orig_luaB_pcall) {
        uintptr_t fn = find_reg("pcall");
        char b[128]; snprintf(b, sizeof b, "find_reg(pcall)=%lx", (unsigned long)fn);
        logline(b);
        if (fn) install_hk("luaB_pcall", (void*)fn, (void*)hk_luaB_pcall, (void**)&orig_luaB_pcall);
    }
    // Hook luaB_load directly
    if (!orig_luaB_load) {
        uintptr_t fn = find_reg("load");
        if (!fn) fn = find_reg("loadstring");
        char b[128]; snprintf(b, sizeof b, "find_reg(load)=%lx", (unsigned long)fn);
        logline(b);
        if (fn) install_hk("luaB_load", (void*)fn, (void*)hk_luaB_load, (void**)&orig_luaB_load);
    }
}

static void try_direct_hooks() {
    // Also try direct dlsym hooks as backup
    if (!orig_load) {
        void* p = dlsym(RTLD_DEFAULT, "luaL_loadbuffer");
        if (p) install_hk("luaL_loadbuffer", p, (void*)hk_loadbuffer, (void**)&orig_load);
    }
    if (!orig_loadx) {
        void* p = dlsym(RTLD_DEFAULT, "luaL_loadbufferx");
        if (p) install_hk("luaL_loadbufferx", p, (void*)hk_loadbufferx, (void**)&orig_loadx);
    }
    if (!orig_pcall) {
        void* p = dlsym(RTLD_DEFAULT, "lua_pcall");
        if (p) install_hk("lua_pcall", p, (void*)hk_pcall, (void**)&orig_pcall);
    }
    if (!orig_pcallk) {
        void* p = dlsym(RTLD_DEFAULT, "lua_pcallk");
        if (p) install_hk("lua_pcallk", p, (void*)hk_pcallk, (void**)&orig_pcallk);
    }
}

static std::atomic<bool> g_first_scan{true};

static void* init_thread(void*) {
    logline("=== init_thread started ===");
    sleep(15);
    logline("=== alive at 15s ===");
    std::thread(server_thread).detach();
    logline("=== server up ===");

    for (int i = 0; i < 60; ++i) {
        try_api_symbols();
        try_hook_luaB();
        try_direct_hooks();
        if (eval_ready() && (orig_luaB_pcall || g_L.load())) {
            logline("=== hooks ready ===");
            break;
        }
        sleep(1);
    }
    if (!eval_ready()) logline("=== hooks never installed ===");
    return nullptr;
}

__attribute__((constructor))
static void luahost_init() {
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
