// luahook.cpp — data-only hook + ARM64 BL scan to auto-find lua API functions.
// No DobbyHook. No nlist. Game opens.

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

typedef int (*luaL_loadbufferx_t)(lua_State*, const char*, size_t, const char*, const char*);
typedef int (*luaL_loadbuffer_t)(lua_State*, const char*, size_t, const char*);
typedef int (*lua_pcallk_t)(lua_State*, int, int, int, intptr_t, void*);
typedef int (*lua_pcall_t)(lua_State*, int, int, int);
typedef const char* (*lua_tolstring_t)(lua_State*, int, size_t*);
typedef void (*lua_settop_t)(lua_State*, int);
typedef int (*lua_gettop_t)(lua_State*);
typedef const char* (*lua_Reader_t)(lua_State*, void*, size_t*);
typedef int (*lua_load_t)(lua_State*, lua_Reader_t, void*, const char*, const char*);

static constexpr uint16_t kPort = 8765;
static constexpr size_t kMaxHeader = 64 * 1024;

static std::atomic<lua_State*> g_L{nullptr};
static lua_CFunction_t orig_pcall = nullptr;
static lua_CFunction_t orig_type = nullptr;
static lua_CFunction_t orig_tostring = nullptr;

static luaL_loadbufferx_t fp_loadx = nullptr;
static luaL_loadbuffer_t  fp_load = nullptr;
static lua_pcallk_t       fp_pcallk = nullptr;
static lua_pcall_t        fp_pcall = nullptr;
static lua_tolstring_t    fp_tolstring = nullptr;
static lua_settop_t       fp_settop = nullptr;
static lua_gettop_t       fp_gettop = nullptr;
static lua_load_t         fp_luaload = nullptr;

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
static std::string to_hex(uintptr_t v) {
    char b[32];
    snprintf(b, sizeof b, "0x%lx", (unsigned long)v);
    return std::string(b);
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

static uintptr_t read_fn_val(const char* name) {
    uintptr_t orig_val = 0;
    uintptr_t field = find_reg_func_addr(name, &orig_val);
    if (field && orig_val) return strip_pac(orig_val);
    return 0;
}

// ============ ARM64 BL scanner ============
static inline bool is_bl(uint32_t i) { return (i & 0xFC000000) == 0x94000000; }
static inline bool is_b(uint32_t i)  { return (i & 0xFC000000) == 0x14000000; }
static inline uintptr_t bl_tgt(uintptr_t pc, uint32_t i) {
    int32_t imm = (int32_t)(i << 6) >> 6;
    return pc + (int64_t)imm * 4;
}
static inline bool is_adrp(uint32_t i) { return (i & 0x9F000000) == 0x90000000; }
static inline bool is_adr(uint32_t i)  { return (i & 0x9F000000) == 0x10000000; }
static inline int rd_of(uint32_t i) { return i & 0x1F; }

struct BlInfo { uintptr_t pc; uintptr_t tgt; int idx; };

static void scan_bls_range(uintptr_t fn, std::vector<BlInfo>& out, int max_inst = 200) {
    out.clear();
    if (fn < g_m.text_lo || fn >= g_m.text_hi) return;
    for (int i = 0; i < max_inst; i++) {
        uintptr_t pc = fn + (uintptr_t)i * 4;
        if (pc + 4 > g_m.text_hi) break;
        uint32_t ins = *(uint32_t*)pc;
        if (is_bl(ins)) {
            uintptr_t t = bl_tgt(pc, ins);
            if (t >= g_m.text_lo && t < g_m.text_hi && t != fn) {
                out.push_back({pc, t, i});
            }
        }
    }
}

static bool x5_loaded_adrp(uintptr_t fn, int idx) {
    for (int k = idx - 1; k >= 0 && k >= idx - 16; k--) {
        uint32_t ins = *(uint32_t*)(fn + (uintptr_t)k * 4);
        if ((is_adrp(ins) || is_adr(ins)) && rd_of(ins) == 5) return true;
    }
    return false;
}
static bool any_adrp(uintptr_t fn, int idx) {
    for (int k = idx - 1; k >= 0 && k >= idx - 12; k--) {
        uint32_t ins = *(uint32_t*)(fn + (uintptr_t)k * 4);
        if (is_adrp(ins) || is_adr(ins)) return true;
    }
    return false;
}
static bool x1_loaded_imm1(uintptr_t fn, int idx) {
    for (int k = idx - 1; k >= 0 && k >= idx - 8; k--) {
        uint32_t ins = *(uint32_t*)(fn + (uintptr_t)k * 4);
        uint32_t op = ins & 0x7F800000;
        if ((op == 0x52800000 || op == 0xD2800000) && rd_of(ins) == 1) {
            uint32_t imm16 = (ins >> 5) & 0xFFFF;
            if (imm16 == 1) return true;
        }
    }
    return false;
}
static bool x1_loaded_small_imm(uintptr_t fn, int idx) {
    for (int k = idx - 1; k >= 0 && k >= idx - 8; k--) {
        uint32_t ins = *(uint32_t*)(fn + (uintptr_t)k * 4);
        uint32_t op = ins & 0x7F800000;
        if ((op == 0x52800000 || op == 0xD2800000) && rd_of(ins) == 1) {
            uint32_t imm16 = (ins >> 5) & 0xFFFF;
            if (imm16 >= 1 && imm16 <= 5) return true;
        }
    }
    return false;
}
static bool calls_target(uintptr_t fn, uintptr_t target) {
    std::vector<BlInfo> sub;
    scan_bls_range(fn, sub, 80);
    for (auto& b : sub) if (b.tgt == target) return true;
    return false;
}

// ============ API discovery ============
static void find_lua_apis() {
    if (!g_m.ok) { logline("apis: main not ok"); return; }

    // 1) lua_tolstring from tonumber (direct call to lua_tolstring)
    uintptr_t fn_tonum = read_fn_val("tonumber");
    if (fn_tonum) {
        std::vector<BlInfo> bls;
        scan_bls_range(fn_tonum, bls, 150);
        for (auto& b : bls) {
            uintptr_t dist = (b.tgt > fn_tonum) ? (b.tgt - fn_tonum) : (fn_tonum - b.tgt);
            if (dist > 0x1000) {
                fp_tolstring = (lua_tolstring_t)b.tgt;
                logline("apis: lua_tolstring(tonumber)=" + to_hex(b.tgt));
                break;
            }
        }
    }

    // 2) lua_gettop from assert
    uintptr_t fn_assert = read_fn_val("assert");
    if (fn_assert) {
        for (int i = 0; i < 80; i++) {
            uintptr_t pc = fn_assert + (uintptr_t)i * 4;
            if (pc + 4 > g_m.text_hi) break;
            uint32_t ins = *(uint32_t*)pc;
            if (is_bl(ins) || is_b(ins)) {
                uintptr_t t = bl_tgt(pc, ins);
                if (t >= g_m.text_lo && t < g_m.text_hi && t != fn_assert) {
                    fp_gettop = (lua_gettop_t)t;
                    logline("apis: lua_gettop(assert)=" + to_hex(t));
                    break;
                }
            }
        }
    }

    // 3) lua_settop from error or assert
    uintptr_t fn_error = read_fn_val("error");
    if (fn_error) {
        std::vector<BlInfo> bls;
        scan_bls_range(fn_error, bls, 150);
        for (auto& b : bls) {
            if (x1_loaded_imm1(fn_error, b.idx)) {
                fp_settop = (lua_settop_t)b.tgt;
                logline("apis: lua_settop(error)=" + to_hex(b.tgt));
                break;
            }
        }
    }
    if (!fp_settop && fn_assert) {
        std::vector<BlInfo> bls;
        scan_bls_range(fn_assert, bls, 150);
        for (auto& b : bls) {
            uintptr_t dist = (b.tgt > fn_assert) ? (b.tgt - fn_assert) : (fn_assert - b.tgt);
            if (dist > 0x1000 && x1_loaded_imm1(fn_assert, b.idx)) {
                fp_settop = (lua_settop_t)b.tgt;
                logline("apis: lua_settop(assert)=" + to_hex(b.tgt));
                break;
            }
        }
    }

    // 4) lua_pcallk from pcall
    uintptr_t fn_pcall = read_fn_val("pcall");
    if (fn_pcall) {
        logline("apis: pcall fn=" + to_hex(fn_pcall));
        std::vector<BlInfo> bls;
        scan_bls_range(fn_pcall, bls, 300);
        for (auto& b : bls) {
            if (x5_loaded_adrp(fn_pcall, b.idx)) {
                fp_pcallk = (lua_pcallk_t)b.tgt;
                logline("apis: lua_pcallk(x5)=" + to_hex(b.tgt));
                break;
            }
        }
        if (!fp_pcallk) {
            for (auto& b : bls) {
                if (any_adrp(fn_pcall, b.idx)) {
                    fp_pcallk = (lua_pcallk_t)b.tgt;
                    logline("apis: lua_pcallk(fb)=" + to_hex(b.tgt));
                    break;
                }
            }
        }
    }

    // 5) luaL_loadbufferx from load / loadstring
    uintptr_t fn_load = read_fn_val("load");
    if (!fn_load) fn_load = read_fn_val("loadstring");
    if (fn_load) {
        logline("apis: load fn=" + to_hex(fn_load));
        std::vector<BlInfo> bls;
        scan_bls_range(fn_load, bls, 250);
        for (auto& b : bls) {
            uintptr_t dist = (b.tgt > fn_load) ? (b.tgt - fn_load) : (fn_load - b.tgt);
            if (dist <= 0x1000) continue;
            if (b.tgt == (uintptr_t)fp_tolstring) continue;
            if (fp_tolstring && calls_target(b.tgt, (uintptr_t)fp_tolstring)) continue;
            if (x1_loaded_small_imm(fn_load, b.idx)) continue;
            int count = 0;
            for (auto& o : bls) if (o.tgt == b.tgt) count++;
            if (count >= 2) continue;
            if (!fp_loadx && !fp_load) {
                fp_loadx = (luaL_loadbufferx_t)b.tgt;
                logline("apis: luaL_loadbufferx=" + to_hex(b.tgt));
                break;
            }
        }
    } else {
        uintptr_t fn_loadfile = read_fn_val("loadfile");
        if (!fn_loadfile) fn_loadfile = read_fn_val("dofile");
        if (fn_loadfile) {
            std::vector<BlInfo> bls;
            scan_bls_range(fn_loadfile, bls, 200);
            uintptr_t loadfilex_tgt = 0;
            for (auto& b : bls) {
                uintptr_t dist = (b.tgt > fn_loadfile) ? (b.tgt - fn_loadfile) : (fn_loadfile - b.tgt);
                if (dist > 0x1000 && !x1_loaded_small_imm(fn_loadfile, b.idx)) {
                    int count = 0;
                    for (auto& o : bls) if (o.tgt == b.tgt) count++;
                    if (count < 2) { loadfilex_tgt = b.tgt; break; }
                }
            }
            if (loadfilex_tgt) {
                std::vector<BlInfo> sub;
                scan_bls_range(loadfilex_tgt, sub, 200);
                for (auto& b : sub) {
                    bool x1_adrp = false;
                    for (int k = b.idx - 1; k >= 0 && k >= b.idx - 16; k--) {
                        uint32_t ins = *(uint32_t*)(loadfilex_tgt + (uintptr_t)k * 4);
                        if ((is_adrp(ins) || is_adr(ins)) && rd_of(ins) == 1) { x1_adrp = true; break; }
                    }
                    if (x1_adrp) {
                        fp_luaload = (lua_load_t)b.tgt;
                        logline("apis: lua_load=" + to_hex(b.tgt));
                        break;
                    }
                }
            }
        }
    }

    logline(std::string("apis: ready=") + (eval_ready() ? "YES" : "NO") +
            " pcallk=" + (fp_pcallk ? "1" : "0") +
            " gettop=" + (fp_gettop ? "1" : "0") +
            " settop=" + (fp_settop ? "1" : "0") +
            " tolstring=" + (fp_tolstring ? "1" : "0") +
            " loadx=" + (fp_loadx ? "1" : "0") +
            " luaload=" + (fp_luaload ? "1" : "0"));
}

static bool eval_ready() {
    return (fp_loadx || fp_load || fp_luaload) &&
           (fp_pcallk || fp_pcall) &&
           fp_tolstring && fp_gettop && fp_settop;
}

// ============ patch_reg_func (data-only) ============
static bool patch_reg_func(const char* name, void* new_func, lua_CFunction_t* out_orig) {
    uintptr_t orig_val = 0;
    uintptr_t field_addr = find_reg_func_addr(name, &orig_val);
    if (!field_addr) {
        logline(std::string("patch_reg: ") + name + " not found");
        return false;
    }
    *out_orig = (lua_CFunction_t)strip_pac(orig_val);

    uintptr_t page = field_addr & ~(uintptr_t)(getpagesize() - 1);
    kern_return_t kr = vm_protect(mach_task_self(), page, getpagesize(), false,
                                  VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY);
    if (kr != KERN_SUCCESS) {
        logline(std::string("patch_reg: ") + name + " vm_protect fail");
        *out_orig = nullptr;
        return false;
    }
    *(void**)field_addr = new_func;
    vm_protect(mach_task_self(), page, getpagesize(), false, VM_PROT_READ);
    logline(std::string("patch_reg: ") + name + " patched");
    return true;
}

// ============ eval ============
struct LoadS { const char* s; size_t size; };
static const char* load_reader(lua_State* L, void* ud, size_t* sz) {
    LoadS* ls = (LoadS*)ud;
    if (ls->size == 0) return nullptr;
    *sz = ls->size;
    ls->size = 0;
    return ls->s;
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

    int saved_top = fp_gettop(L);

    std::string wrapper =
        "local __v = (function(...)\n"
        + job.code +
        "\nend)()\n"
        "return tostring(__v)";

    int rc = 0;
    if (fp_loadx) {
        rc = fp_loadx(L, wrapper.c_str(), wrapper.size(), "=injected", nullptr);
    } else if (fp_load) {
        rc = fp_load(L, wrapper.c_str(), wrapper.size(), "=injected");
    } else if (fp_luaload) {
        LoadS ls{ wrapper.c_str(), wrapper.size() };
        rc = fp_luaload(L, load_reader, &ls, "=injected", nullptr);
    } else {
        rc = -1;
    }

    std::string out;
    if (rc != 0) {
        size_t n = 0;
        const char* err = fp_tolstring(L, -1, &n);
        out = "{\"error\":" + jesc(err ? err : "load error") + "}";
        fp_settop(L, saved_top);
    } else {
        int pc = fp_pcallk ? fp_pcallk(L, 0, 1, 0, 0, nullptr)
                           : fp_pcall(L, 0, 1, 0);
        if (pc != 0) {
            size_t n = 0;
            const char* err = fp_tolstring(L, -1, &n);
            out = "{\"error\":" + jesc(err ? err : "runtime error") + "}";
        } else {
            size_t n = 0;
            const char* res = fp_tolstring(L, -1, &n);
            if (res && n > 0) {
                std::string raw(res, n);
                out = "{\"result\":" + jesc(raw.c_str()) + "}";
            } else {
                out = "{\"result\":null}";
            }
        }
        fp_settop(L, saved_top);
    }

    { std::lock_guard<std::mutex> lk(g_result_mu); g_result_id = job.id; g_result = std::move(out); }
    g_in_eval = false;
}

// ============ hooks ============
static int hk_pcall(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        logline("HOOK pcall L=" + to_hex((uintptr_t)L));
    }
    run_pending(L);
    return orig_pcall(L);
}
static int hk_type(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        logline("HOOK type L=" + to_hex((uintptr_t)L));
    }
    run_pending(L);
    return orig_type(L);
}
static int hk_tostring(lua_State* L) {
    lua_State* expected = nullptr;
    if (g_L.compare_exchange_strong(expected, L)) {
        logline("HOOK tostring L=" + to_hex((uintptr_t)L));
    }
    run_pending(L);
    return orig_tostring(L);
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
            "{\"luaState\":%s,\"evalReady\":%s,\"pcallk\":\"%p\",\"gettop\":\"%p\","
            "\"settop\":\"%p\",\"tolstring\":\"%p\",\"loadx\":\"%p\",\"luaload\":\"%p\"}",
            g_L.load() ? "true" : "false", eval_ready() ? "true" : "false",
            (void*)fp_pcallk, (void*)fp_gettop, (void*)fp_settop,
            (void*)fp_tolstring, (void*)fp_loadx, (void*)fp_luaload);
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

static void* init_thread(void*) {
    logline("thread start");
    std::thread(server_thread).detach();
    logline("server started");
    for (;;) sleep(3600);
    return nullptr;
}

__attribute__((constructor))
static void init() {
    logline("constructor");
    init_main();
    logline(std::string("main ok=") + (g_m.ok ? "yes" : "no"));

    if (g_m.ok) {
        // Discover APIs BEFORE patching so find_reg returns real luaB_* funcs
        find_lua_apis();
        patch_reg_func("pcall", (void*)hk_pcall, &orig_pcall);
        patch_reg_func("type", (void*)hk_type, &orig_type);
        patch_reg_func("tostring", (void*)hk_tostring, &orig_tostring);
    }

    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
