// luahook.cpp — DATA-ONLY hook. No DobbyHook. No code patch. Only pointer swap in luaL_Reg.
// Constructor patches base_funcs for "pcall" and "type" (func ptrs only — data write).
// Thread serves HTTP + captures L on first pcall/type call.

#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <mach-o/nlist.h>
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
#include <atomic>
#include <mutex>
#include <thread>
#include <deque>
#include <chrono>

using lua_State = void;
typedef int (*lua_CFunction_t)(lua_State*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;

static std::atomic<lua_State*> g_L{nullptr};
static lua_CFunction_t orig_pcall = nullptr;
static lua_CFunction_t orig_type = nullptr;
static lua_CFunction_t orig_tostring = nullptr;

// API pointers via nlist scan
typedef int (*luaL_loadbufferx_t)(lua_State*, const char*, size_t, const char*, const char*);
typedef int (*luaL_loadbuffer_t)(lua_State*, const char*, size_t, const char*);
typedef int (*lua_pcallk_t)(lua_State*, int, int, int, intptr_t, void*);
typedef int (*lua_pcall_t)(lua_State*, int, int, int);
typedef const char* (*lua_tolstring_t)(lua_State*, int, size_t*);
typedef void (*lua_settop_t)(lua_State*, int);

static luaL_loadbufferx_t fp_loadx = nullptr;
static luaL_loadbuffer_t fp_load = nullptr;
static lua_pcallk_t fp_pcallk = nullptr;
static lua_pcall_t fp_pcall = nullptr;
static lua_tolstring_t fp_tolstring = nullptr;
static lua_settop_t fp_settop = nullptr;

struct Job { uint64_t id; std::string code; };
static std::mutex g_queue_mu, g_result_mu, g_req_mu;
static std::deque<Job> g_queue;
static std::atomic<size_t> g_pending{0};
static std::atomic<uint64_t> g_next_id{1};
static uint64_t g_result_id = 0;
static std::string g_result;
static std::atomic<bool> g_in_eval{false};
static std::atomic<bool> g_server_started{false};
static std::atomic<bool> g_nlist_done{false};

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

// ============ main image scan ============
struct Seg { uintptr_t lo, hi; };
struct Main {
    bool ok = false;
    intptr_t slide = 0;
    uintptr_t text_lo = 0, text_hi = 0;
    uintptr_t cstr_lo = 0, cstr_hi = 0;
    std::vector<Seg> data;
};
static Main g_m;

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
                uintptr_t lo = (uintptr_t)(g_m.slide + seg->vmaddr);
                uintptr_t hi = lo + (uintptr_t)seg->vmsize;
                g_m.data.push_back({lo, hi});
            }
        }
        cmd = (const struct load_command*)((const char*)cmd + cmd->cmdsize);
    }
    char b[256];
    snprintf(b, sizeof b, "main: text=%lx-%lx cstr=%lx-%lx data=%zu",
             (unsigned long)g_m.text_lo, (unsigned long)g_m.text_hi,
             (unsigned long)g_m.cstr_lo, (unsigned long)g_m.cstr_hi,
             g_m.data.size());
    logline(b);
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
            if (q == (const unsigned char*)g_m.cstr_lo || q[-1] == 0) return (uintptr_t)q;
        }
        p = q + 1;
    }
    return 0;
}

// find luaL_Reg entry: {name_ptr, func_ptr}. Returns func_ptr ADDRESS (so we can overwrite).
static uintptr_t find_reg_func_addr(const char* name, uintptr_t* out_orig_val) {
    uintptr_t str = find_cstr(name);
    if (!str) return 0;
    uintptr_t target = strip_pac(str);
    for (auto& seg : g_m.data) {
        uintptr_t p = (seg.lo + 7) & ~7ULL;
        for (; p + 16 <= seg.hi; p += 8) {
            uintptr_t v = *(uintptr_t*)p;
            if (v == target || strip_pac(v) == target) {
                uintptr_t fn_field_addr = p + 8;
                uintptr_t fn_val = *(uintptr_t*)fn_field_addr;
                uintptr_t fn_stripped = strip_pac(fn_val);
                if (fn_stripped >= g_m.text_lo && fn_stripped < g_m.text_hi) {
                    if (out_orig_val) *out_orig_val = fn_val;
                    return fn_field_addr;
                }
            }
        }
    }
    return 0;
}

// ============ data-only hook install ============
static bool patch_reg_func(const char* name, void* new_func, lua_CFunction_t* out_orig) {
    uintptr_t orig_val = 0;
    uintptr_t field_addr = find_reg_func_addr(name, &orig_val);
    if (!field_addr) {
        logline(std::string("patch_reg: ") + name + " not found");
        return false;
    }
    char b[160];
    snprintf(b, sizeof b, "patch_reg: %s field=%lx orig_val=%lx",
             name, (unsigned long)field_addr, (unsigned long)orig_val);
    logline(b);

    // Save original
    *out_orig = (lua_CFunction_t)strip_pac(orig_val);

    // Make page writable
    uintptr_t page = field_addr & ~(uintptr_t)(getpagesize() - 1);
    kern_return_t kr = vm_protect(mach_task_self(), page, getpagesize(), false,
                                  VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY);
    if (kr != KERN_SUCCESS) {
        snprintf(b, sizeof b, "patch_reg: %s vm_protect failed kr=%d", name, kr);
        logline(b);
        *out_orig = nullptr;
        return false;
    }

    // Write new func pointer (plain — data store, no PAC applied)
    *(void**)field_addr = new_func;

    // Restore read-only
    vm_protect(mach_task_self(), page, getpagesize(), false, VM_PROT_READ);
    logline(std::string("patch_reg: ") + name + " patched");
    return true;
}

// ============ hooks ============
static void run_pending(lua_State* L);

static int hk_pcall(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        char b[64];
        snprintf(b, sizeof b, "HOOK pcall fired L=%p", L);
        logline(b);
    }
    run_pending(L);
    return orig_pcall(L);
}

static int hk_type(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        char b[64];
        snprintf(b, sizeof b, "HOOK type fired L=%p", L);
        logline(b);
    }
    run_pending(L);
    return orig_type(L);
}

static int hk_tostring(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        char b[64];
        snprintf(b, sizeof b, "HOOK tostring fired L=%p", L);
        logline(b);
    }
    run_pending(L);
    return orig_tostring(L);
}

// ============ nlist scan for API functions ============
static void* nlist_find(const char* name) {
    const struct mach_header_64* hdr = (const struct mach_header_64*)_dyld_get_image_header(0);
    if (!hdr || hdr->magic != MH_MAGIC_64) return nullptr;
    if (hdr->ncmds > 5000) return nullptr;
    intptr_t slide = _dyld_get_image_vmaddr_slide(0);

    const struct load_command* lc = (const struct load_command*)(hdr + 1);
    struct symtab_command* symtab = nullptr;
    const struct segment_command_64* linkedit = nullptr;

    for (uint32_t i = 0; i < hdr->ncmds; i++) {
        if (lc->cmdsize < sizeof(*lc) || lc->cmdsize > 100000) return nullptr;
        if (lc->cmd == LC_SYMTAB) symtab = (struct symtab_command*)lc;
        else if (lc->cmd == LC_SEGMENT_64) {
            const struct segment_command_64* s = (const struct segment_command_64*)lc;
            if (strcmp(s->segname, "__LINKEDIT") == 0) linkedit = s;
        }
        lc = (const struct load_command*)((const char*)lc + lc->cmdsize);
    }
    if (!symtab || !linkedit) return nullptr;
    if (!symtab->nsyms || symtab->nsyms > 500000) return nullptr;
    if (symtab->symoff < linkedit->fileoff) return nullptr;
    if (symtab->stroff < linkedit->fileoff) return nullptr;

    uintptr_t linkedit_vm = linkedit->vmaddr + slide;
    uintptr_t nlist_off = symtab->symoff - linkedit->fileoff;
    uintptr_t strtab_off = symtab->stroff - linkedit->fileoff;

    if (nlist_off >= linkedit->vmsize) return nullptr;
    if (strtab_off >= linkedit->vmsize) return nullptr;
    if (nlist_off + (uintptr_t)symtab->nsyms * sizeof(struct nlist_64) > linkedit->vmsize) return nullptr;

    const struct nlist_64* nl = (const struct nlist_64*)(linkedit_vm + nlist_off);
    const char* strtab = (const char*)(linkedit_vm + strtab_off);
    size_t strtab_size = linkedit->vmsize - strtab_off;

    for (uint32_t i = 0; i < symtab->nsyms; i++) {
        if (nl[i].n_type & N_STAB) continue;
        if (!nl[i].n_un.n_strx) continue;
        if (nl[i].n_un.n_strx >= strtab_size) continue;
        const char* s = strtab + nl[i].n_un.n_strx;
        const char* cmp = (s[0] == '_') ? s + 1 : s;
        if (strcmp(cmp, name) == 0 && nl[i].n_value) {
            return (void*)(nl[i].n_value + slide);
        }
    }
    return nullptr;
}

static void try_nlist_api() {
    if (g_nlist_done.exchange(true)) return;
    logline("nlist: start");
    fp_loadx = (luaL_loadbufferx_t)nlist_find("luaL_loadbufferx");
    if (!fp_loadx) fp_loadx = (luaL_loadbufferx_t)dlsym(RTLD_DEFAULT, "luaL_loadbufferx");
    logline(std::string("nlist: loadx=") + (fp_loadx ? "ok" : "0"));

    fp_load = (luaL_loadbuffer_t)nlist_find("luaL_loadbuffer");
    if (!fp_load) fp_load = (luaL_loadbuffer_t)dlsym(RTLD_DEFAULT, "luaL_loadbuffer");
    logline(std::string("nlist: load=") + (fp_load ? "ok" : "0"));

    fp_pcallk = (lua_pcallk_t)nlist_find("lua_pcallk");
    if (!fp_pcallk) fp_pcallk = (lua_pcallk_t)dlsym(RTLD_DEFAULT, "lua_pcallk");
    logline(std::string("nlist: pcallk=") + (fp_pcallk ? "ok" : "0"));

    fp_pcall = (lua_pcall_t)nlist_find("lua_pcall");
    if (!fp_pcall) fp_pcall = (lua_pcall_t)dlsym(RTLD_DEFAULT, "lua_pcall");
    logline(std::string("nlist: pcall=") + (fp_pcall ? "ok" : "0"));

    fp_tolstring = (lua_tolstring_t)nlist_find("lua_tolstring");
    if (!fp_tolstring) fp_tolstring = (lua_tolstring_t)dlsym(RTLD_DEFAULT, "lua_tolstring");
    logline(std::string("nlist: tolstring=") + (fp_tolstring ? "ok" : "0"));

    fp_settop = (lua_settop_t)nlist_find("lua_settop");
    if (!fp_settop) fp_settop = (lua_settop_t)dlsym(RTLD_DEFAULT, "lua_settop");
    logline(std::string("nlist: settop=") + (fp_settop ? "ok" : "0"));
}

// ============ eval ============
static bool eval_ready() {
    return (fp_loadx || fp_load) && (fp_pcallk || fp_pcall) && fp_tolstring && fp_settop;
}

static int do_load(lua_State* L, const std::string& c) {
    if (fp_loadx) return fp_loadx(L, c.c_str(), c.size(), "=injected", nullptr);
    return fp_load(L, c.c_str(), c.size(), "=injected");
}
static int do_pcall(lua_State* L) {
    if (fp_pcallk) return fp_pcallk(L, 0, 1, 0, 0, nullptr);
    return fp_pcall(L, 0, 1, 0);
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
    if (!eval_ready()) { reply(fd, 200, "{\"error\":\"no lua api\"}"); return; }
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
            "{\"luaState\":%s,\"evalReady\":%s,\"pcall\":\"%p\",\"type\":\"%p\","
            "\"loadx\":\"%p\",\"pcallk\":\"%p\",\"tolstring\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)orig_pcall, (void*)orig_type,
            (void*)fp_loadx, (void*)fp_pcallk, (void*)fp_tolstring);
        reply(cfd, 200, sb); close(cfd); return;
    }
    if (g && path == "/log") {
        std::string log_path = std::string(getenv("HOME") ?: "") + "/Documents/luahook.log";
        FILE* f = fopen(log_path.c_str(), "rb");
        if (!f) { reply(cfd, 200, "{\"error\":\"log missing\"}"); close(cfd); return; }
        fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
        if (sz > 65536) { fseek(f, sz - 65536, SEEK_SET); }
        std::string content;
        char b[4096]; size_t n;
        while ((n = fread(b, 1, sizeof b, f)) > 0) content.append(b, n);
        fclose(f);
        reply(cfd, 200, "{\"log\":" + jesc(content.c_str()) + "}");
        close(cfd); return;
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

// ============ thread: nlist scan + server ============
static void* init_thread(void*) {
    logline("thread start");
    sleep(20);
    logline("alive at 20s");
    try_nlist_api();
    if (!g_server_started.exchange(true)) std::thread(server_thread).detach();
    logline("server started");
    // wait forever
    for (;;) sleep(3600);
    return nullptr;
}

// ============ constructor: patch base_funcs, spawn thread ============
__attribute__((constructor))
static void init() {
    logline("constructor");
    init_main();
    logline(std::string("main ok=") + (g_m.ok ? "yes" : "no"));

    if (g_m.ok) {
        // Patch pcall
        if (patch_reg_func("pcall", (void*)hk_pcall, &orig_pcall)) {
            logline("pcall patched OK");
        } else {
            logline("pcall patch FAIL");
        }

        // Patch type (very common — fires fast)
        if (patch_reg_func("type", (void*)hk_type, &orig_type)) {
            logline("type patched OK");
        } else {
            logline("type patch FAIL");
        }

        // Patch tostring (backup)
        if (patch_reg_func("tostring", (void*)hk_tostring, &orig_tostring)) {
            logline("tostring patched OK");
        } else {
            logline("tostring patch FAIL");
        }
    }

    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
