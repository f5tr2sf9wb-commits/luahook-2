// luahook.cpp — ONE hook. ONE log line. No nlist, no server, no eval.
#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <unistd.h>
#include <pthread.h>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <atomic>

extern "C" int DobbyHook(void* address, void* replace, void** origin);

using lua_State = void;
typedef int (*luaB_fn_t)(lua_State*);

static luaB_fn_t orig_pcall = nullptr;
static std::atomic<bool> g_called{false};

static void logline(const std::string& s) {
    const char* h = getenv("HOME");
    if (!h) return;
    std::string p = std::string(h) + "/Documents/luahook.log";
    FILE* f = fopen(p.c_str(), "a");
    if (f) { fprintf(f, "%s\n", s.c_str()); fclose(f); }
}

static uintptr_t strip_pac(uintptr_t p) { return p & 0x0000FFFFFFFFFFFFULL; }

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

static int hk_pcall(lua_State* L) {
    if (!g_called.exchange(true)) {
        char b[64];
        snprintf(b, sizeof b, "HOOK FIRED L=%p", L);
        logline(b);
    }
    return orig_pcall(L);
}

static void* init_thread(void*) {
    logline("thread start");
    sleep(20);
    logline("thread awake");
    init_main();
    logline(std::string("main ok=") + (g_m.ok ? "yes" : "no"));
    if (!g_m.ok) return nullptr;

    uintptr_t fn = find_reg("pcall");
    char b[128];
    snprintf(b, sizeof b, "find_reg(pcall)=%lx", (unsigned long)fn);
    logline(b);

    if (fn) {
        int rc = DobbyHook((void*)fn, (void*)hk_pcall, (void**)&orig_pcall);
        snprintf(b, sizeof b, "DobbyHook rc=%d orig=%p", rc, (void*)orig_pcall);
        logline(b);
    }
    return nullptr;
}

__attribute__((constructor))
static void init() {
    logline("constructor");
    pthread_t t;
    if (pthread_create(&t, nullptr, init_thread, nullptr) == 0) pthread_detach(t);
}
