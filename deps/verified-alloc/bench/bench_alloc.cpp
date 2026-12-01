// bench_alloc.cpp - alloc.h vs the original C++ library vs malloc.
//
// Built twice by CMakeLists.txt from this one source:
//   bench_alloc_orig    -I reference/tlsf-allocator/include  (the user's C++ library)
//   bench_alloc_compat  -I compat (alloc.h through the C++ wrapper); also
//                       defines BENCH_HAVE_C and runs alloc.h's C API directly
//                       (alloc.h-C; for the pool also alloc.h-Cs, pool_t over
//                       aligned_alloc like tlsf::Pool's default backing).
// Both binaries also run malloc/free on the same workloads.
//
// Each workload runs R repetitions, implementations interleaved within a
// repetition. Every repetition does an untimed warm-up pass, a timed pass
// (ns/op = time / (allocs + frees)) and a pass that times each operation
// separately (tail latency). Random traces are generated once, up front, so
// no RNG runs inside the timed loops. Every allocation is written to (one
// byte), so malloc/free pairs cannot be elided.
//
// Output: one line per (workload, implementation):
//   workload impl  ns/op median [min max]  latency p99 p99.9 p99.99 max (ns)
// Latency percentiles are over all R passes pooled; max_med is the median
// over repetitions of each pass's maximum. Each latency includes one clock
// read; on macOS the clock ticks every 41.7 ns, so values below that are 0
// or 42.

#include <tlsf/allocator.hpp>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <random>
#include <string>
#include <vector>

#ifndef BENCH_FLAVOUR
#define BENCH_FLAVOUR "unknown"
#endif

using Clock = std::chrono::steady_clock;

static inline uint64_t now_ns()
{
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now().time_since_epoch()).count());
}

// ---------------------------------------------------------------------------
// Traces
// ---------------------------------------------------------------------------

// One step: allocate size bytes into slot live[n++], or free live[idx]
// (swap-remove). The trace never depends on the allocator's answers.
struct Step {
    uint32_t is_alloc;
    uint32_t arg; // size for an alloc, index into the live set for a free
};

struct Trace {
    std::string name;
    std::vector<Step> steps;
    std::size_t align;
    std::size_t max_live;
    std::size_t nops;
};

// n allocations of size(i), then n frees in allocation order.
template <typename SizeFn>
static Trace batch_trace(const char* name, std::size_t n, std::size_t align, SizeFn size)
{
    Trace t;
    t.name = name;
    t.align = align;
    t.max_live = n;
    for (std::size_t i = 0; i < n; i++) {
        t.steps.push_back(Step{1u, static_cast<uint32_t>(size(i))});
    }
    // In batch mode the runner frees live[arg] without compacting the set.
    for (std::size_t i = 0; i < n; i++) {
        t.steps.push_back(Step{0u, static_cast<uint32_t>(i)});
    }
    t.nops = 2 * n;
    return t;
}

// Random alloc/free with at most max_live live blocks; ends by freeing all.
template <typename SizeFn>
static Trace random_trace(const char* name, std::size_t n, std::size_t max_live, std::size_t align,
                          uint32_t seed, SizeFn size)
{
    Trace t;
    t.name = name;
    t.align = align;
    t.max_live = max_live;
    std::mt19937 rng(seed);
    std::size_t live = 0;
    for (std::size_t i = 0; i < n; i++) {
        bool do_alloc = (live == 0) || (((rng() % 2u) == 0u) && (live < max_live));
        if (do_alloc) {
            t.steps.push_back(Step{1u, static_cast<uint32_t>(size(rng))});
            live++;
        } else {
            t.steps.push_back(Step{0u, static_cast<uint32_t>(rng() % live)});
            live--;
        }
    }
    while (live > 0) {
        t.steps.push_back(Step{0u, static_cast<uint32_t>(live - 1)});
        live--;
    }
    t.nops = t.steps.size();
    return t;
}

// ---------------------------------------------------------------------------
// Implementations: open(), alloc(n, al), free(p), close()
// ---------------------------------------------------------------------------

static constexpr std::size_t kArena = 512ul * 1024ul * 1024ul;
static char* g_arena = nullptr;

struct MallocImpl {
    static const char* name() { return "malloc"; }
    void open() {}
    void* alloc(std::size_t n, std::size_t al)
    {
        void* p = nullptr;
        if (al <= 16) {
            p = std::malloc(n);
        } else if (posix_memalign(&p, al, n) != 0) {
            p = nullptr;
        }
        return p;
    }
    void free(void* p) { std::free(p); }
    void close() {}
};

// tlsf::Allocator from whichever headers this binary was built with.
struct TlsfCppImpl {
    std::unique_ptr<tlsf::Allocator> a;
    static const char* name() { return BENCH_FLAVOUR "-cpp"; }
    void open() { a.reset(new tlsf::Allocator(g_arena, kArena)); }
    void* alloc(std::size_t n, std::size_t al) { return a->allocate(n, al); }
    void free(void* p) { a->deallocate(p); }
    void close() { a.reset(); }
};

#ifdef BENCH_HAVE_C
// alloc.h's C API with no wrapper (no stats, no exceptions).
// The control structures live on the heap and their address escapes, as in
// a real program; a non-escaping local would let the compiler keep fields in
// registers across the loop and flatter the C rows.
void* volatile g_escape = nullptr;

struct AllocHImpl {
    tlsf_t* h = nullptr;
    static const char* name() { return "alloc.h-C"; }
    void open()
    {
        h = new tlsf_t;
        g_escape = h;
        tlsf_init(h, nullptr, nullptr, 0);
        (void)tlsf_add_region(h, g_arena, kArena);
    }
    void* alloc(std::size_t n, std::size_t al) { return tlsf_alloc(h, n, al); }
    void free(void* p) { tlsf_free(h, p); }
    void close() { delete h; }
};
#endif

// ---------------------------------------------------------------------------
// Runner
// ---------------------------------------------------------------------------

struct Result {
    std::vector<double> ns_per_op;  // one per repetition
    std::vector<uint32_t> lat;      // pooled per-op latencies (ns)
    std::vector<uint32_t> pass_max; // per-repetition maximum
};

// Runs the trace once. lat == nullptr: untimed per op. Returns elapsed ns.
template <typename Impl>
static uint64_t run(Impl& impl, const Trace& t, std::vector<void*>& live, bool batch, uint32_t* lat)
{
    std::size_t n = 0;
    std::size_t k = 0;
    uint64_t t0 = now_ns();
    for (const Step& s : t.steps) {
        uint64_t a = (lat != nullptr) ? now_ns() : 0;
        if (s.is_alloc != 0u) {
            void* p = impl.alloc(s.arg, t.align);
            *static_cast<volatile char*>(p) = static_cast<char>(n);
            live[n] = p;
            n++;
        } else if (batch) {
            impl.free(live[s.arg]);
        } else {
            void* p = live[s.arg];
            live[s.arg] = live[n - 1];
            n--;
            impl.free(p);
        }
        if (lat != nullptr) {
            lat[k] = static_cast<uint32_t>(now_ns() - a);
        }
        k++;
    }
    return now_ns() - t0;
}

template <typename Impl>
static void one_rep(Impl& impl, const Trace& t, bool batch, std::vector<void*>& live, Result& r,
                    std::vector<uint32_t>& scratch)
{
    impl.open();
    (void)run(impl, t, live, batch, nullptr);
    uint64_t ns = run(impl, t, live, batch, nullptr);
    r.ns_per_op.push_back(static_cast<double>(ns) / static_cast<double>(t.nops));
    (void)run(impl, t, live, batch, scratch.data());
    uint32_t mx = 0;
    for (uint32_t v : scratch) {
        mx = std::max(mx, v);
    }
    r.pass_max.push_back(mx);
    r.lat.insert(r.lat.end(), scratch.begin(), scratch.end());
    impl.close();
}

template <typename T>
static T median(std::vector<T> v)
{
    std::sort(v.begin(), v.end());
    return v[v.size() / 2];
}

static void report(const char* workload, const char* impl, Result& r)
{
    std::vector<double>& v = r.ns_per_op;
    std::sort(v.begin(), v.end());
    std::sort(r.lat.begin(), r.lat.end());
    std::size_t n = r.lat.size();
    std::printf("%-28s %-11s ns/op %7.2f [%7.2f %7.2f]  lat p99 %4u p99.9 %5u p99.99 %6u max %8u max_med %7u\n",
                workload, impl, v[v.size() / 2], v.front(), v.back(), r.lat[(n * 99) / 100],
                r.lat[(n * 999) / 1000], r.lat[(n * 9999) / 10000], r.lat[n - 1], median(r.pass_max));
    std::fflush(stdout);
}

// argv[2], if given, runs only the workloads whose name contains it.
static const char* g_filter = nullptr;

static bool selected(const Trace& t)
{
    return (g_filter == nullptr) || (t.name.find(g_filter) != std::string::npos);
}

static void heap_workload_run(const Trace& t, bool batch, int reps)
{
    std::vector<void*> live(t.max_live + 1);
    std::vector<uint32_t> scratch(t.nops);
    MallocImpl m;
    TlsfCppImpl c;
    Result rm, rc;
#ifdef BENCH_HAVE_C
    AllocHImpl h;
    Result rh;
#endif
    for (int i = 0; i < reps; i++) {
        one_rep(m, t, batch, live, rm, scratch);
        one_rep(c, t, batch, live, rc, scratch);
#ifdef BENCH_HAVE_C
        one_rep(h, t, batch, live, rh, scratch);
#endif
    }
    report(t.name.c_str(), MallocImpl::name(), rm);
    report(t.name.c_str(), TlsfCppImpl::name(), rc);
#ifdef BENCH_HAVE_C
    report(t.name.c_str(), AllocHImpl::name(), rh);
#endif
}

static void heap_workload(const Trace& t, bool batch, int reps)
{
    if (selected(t)) {
        heap_workload_run(t, batch, reps);
    }
}

// ---------------------------------------------------------------------------
// Pool workloads: fixed 64-byte objects
// ---------------------------------------------------------------------------

struct Obj64 {
    char data[64];
};

static constexpr std::size_t kRows = 1024;

struct MallocPool {
    static const char* name() { return "malloc"; }
    void open() {}
    void* alloc(std::size_t, std::size_t) { return std::malloc(sizeof(Obj64)); }
    void free(void* p) { std::free(p); }
    void close() {}
};

// tlsf::Pool with its default backing allocator (aligned_alloc).
struct CppPool {
    std::unique_ptr<tlsf::Pool<Obj64, kRows>> p;
    static const char* name() { return BENCH_FLAVOUR "-cpp"; }
    void open() { p.reset(new tlsf::Pool<Obj64, kRows>()); }
    void* alloc(std::size_t, std::size_t) { return p->allocate(); }
    void free(void* x) { p->deallocate(static_cast<Obj64*>(x)); }
    void close() { p.reset(); }
};

#ifdef BENCH_HAVE_C
// pool_t over a TLSF heap (the intended use: chunks come from the heap).
struct CPool {
    tlsf_t* h = nullptr;
    pool_t* p = nullptr;
    static const char* name() { return "alloc.h-C"; }
    void open()
    {
        h = new tlsf_t;
        p = new pool_t;
        g_escape = p;
        tlsf_init(h, nullptr, nullptr, 0);
        (void)tlsf_add_region(h, g_arena, kArena);
        (void)pool_init(p, tlsf_chunk_source(h), sizeof(Obj64), alignof(Obj64), kRows);
    }
    void* alloc(std::size_t, std::size_t) { return pool_alloc(p); }
    void free(void* x) { pool_free(p, x); }
    void close()
    {
        pool_destroy(p);
        delete p;
        delete h;
    }
};

// pool_t over aligned_alloc, the same backing as tlsf::Pool's default.
static void* sys_chunk_alloc(void*, std::size_t bytes, std::size_t align)
{
    return std::aligned_alloc(align, ((bytes + align - 1) / align) * align);
}

static void sys_chunk_free(void*, void* p) { std::free(p); }

struct CPoolSys {
    pool_t* p = nullptr;
    static const char* name() { return "alloc.h-Cs"; }
    void open()
    {
        chunk_source src;
        src.alloc = sys_chunk_alloc;
        src.free = sys_chunk_free;
        src.ctx = nullptr;
        p = new pool_t;
        g_escape = p;
        (void)pool_init(p, src, sizeof(Obj64), alignof(Obj64), kRows);
    }
    void* alloc(std::size_t, std::size_t) { return pool_alloc(p); }
    void free(void* x) { pool_free(p, x); }
    void close()
    {
        pool_destroy(p);
        delete p;
    }
};
#endif

static void pool_workload_run(const Trace& t, bool batch, int reps)
{
    std::vector<void*> live(t.max_live + 1);
    std::vector<uint32_t> scratch(t.nops);
    MallocPool m;
    CppPool c;
    Result rm, rc;
#ifdef BENCH_HAVE_C
    CPool h;
    CPoolSys hs;
    Result rh, rhs;
#endif
    for (int i = 0; i < reps; i++) {
        one_rep(m, t, batch, live, rm, scratch);
        one_rep(c, t, batch, live, rc, scratch);
#ifdef BENCH_HAVE_C
        one_rep(h, t, batch, live, rh, scratch);
        one_rep(hs, t, batch, live, rhs, scratch);
#endif
    }
    report(t.name.c_str(), MallocPool::name(), rm);
    report(t.name.c_str(), CppPool::name(), rc);
#ifdef BENCH_HAVE_C
    report(t.name.c_str(), CPool::name(), rh);
    report(t.name.c_str(), CPoolSys::name(), rhs);
#endif
}

static void pool_workload(const Trace& t, bool batch, int reps)
{
    if (selected(t)) {
        pool_workload_run(t, batch, reps);
    }
}

int main(int argc, char** argv)
{
    int reps = (argc > 1) ? std::atoi(argv[1]) : 21;
    if (reps < 1) {
        reps = 1;
    }
    if (argc > 2) {
        g_filter = argv[2];
    }
    // One arena for every TLSF run, touched once so page faults stay out.
    g_arena = static_cast<char*>(std::malloc(kArena));
    std::memset(g_arena, 0, kArena);

    std::printf("bench_alloc flavour=%s reps=%d\n", BENCH_FLAVOUR, reps);

    std::mt19937 rng(42);
    std::vector<std::size_t> mixed;
    for (int i = 0; i < 50000; i++) {
        mixed.push_back(16 + (rng() % 8192));
    }

    // Heap: the shapes of benchmark.cpp / benchmark_comprehensive.cpp /
    // benchmark_latency.cpp.
    heap_workload(batch_trace("heap fixed 64B x100k", 100000, 8, [](std::size_t) { return 64; }),
                  true, reps);
    heap_workload(batch_trace("heap fixed 1KB x50k", 50000, 8, [](std::size_t) { return 1024; }),
                  true, reps);
    heap_workload(batch_trace("heap fixed 16KB x10k", 10000, 8, [](std::size_t) { return 16384; }),
                  true, reps);
    heap_workload(batch_trace("heap mixed 16B-8KB x50k", 50000, 8,
                              [&](std::size_t i) { return mixed[i]; }),
                  true, reps);
    heap_workload(random_trace("heap rand 64B-1KB live<=500", 1000000, 500, 8, 123,
                               [](std::mt19937& r) { return 64 + (r() % 1024); }),
                  false, reps);
    heap_workload(random_trace("heap rand 64B-2KB live<=10k", 1000000, 10000, 8, 7,
                               [](std::mt19937& r) { return 64 + (r() % 2048); }),
                  false, reps);
    heap_workload(random_trace("heap rand 16B-16KB al64", 1000000, 2000, 64, 9,
                               [](std::mt19937& r) { return 16 + (r() % 16384); }),
                  false, reps);

    // Pool: 64-byte objects, chunks of 1024 rows.
    pool_workload(batch_trace("pool 64B x100k", 100000, 8, [](std::size_t) { return 64; }), true,
                  reps);
    pool_workload(random_trace("pool rand 64B live<=1000", 1000000, 1000, 8, 42,
                               [](std::mt19937&) { return 64; }),
                  false, reps);

    std::free(g_arena);
    return 0;
}
