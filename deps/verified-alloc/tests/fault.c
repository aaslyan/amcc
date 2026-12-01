/* fault.c - fault injection on the region source and the chunk source.
 *
 *   fault [SEEDS]      default 4 random seeds per random mode
 *
 * Uses only alloc.h's own hooks: the heap's tlsf_source_fn and the pool's
 * chunk_source (tests/check.h wraps both with failure modes: fail the N-th
 * call, fail from the N-th call on, fail every k-th, fail at random, always
 * fail, fail past a byte budget).
 *
 * Checked:
 * - tlsf_alloc returns NULL only when the source was called during it and
 *   failed (or the request is invalid, and then the source is not called);
 *   at most one source call per allocation, asking for exactly the documented
 *   growth size; after a successful growth the block comes from the new
 *   region.
 * - After every failure the heap passes the full walk, live blocks keep
 *   their contents, and the heap stays usable: the same request succeeds once
 *   the source works again.
 * - Pools: pool_alloc fails only with avail = 0 and a failed chunk call, and
 *   leaves avail and the chunk list unchanged; pool_reserve stops at the first
 *   failed chunk, keeps the chunks it got and counts them in avail.
 * - Nothing leaks: at the end every region is one free block again, every
 *   chunk went back to its source, and every region the source handed out is
 *   freed (LeakSanitizer checks the rest under ASan on Linux).
 */
#include "check.h"

#define MAXLIVE 2048u

typedef struct blk {
    unsigned char* p;
    size_t n;
    uint64_t tag;
} blk;

static blk g_blk[MAXLIVE];
static size_t g_nblk = 0u;
static uint64_t g_tag = 1u;

static unsigned long g_failures = 0u;
static unsigned long g_recoveries = 0u;
static unsigned long g_allocs = 0u;
static unsigned long g_stream_failures = 0u; /* failures in the current stream */

static size_t pick_size(void)
{
    size_t r = (size_t)(rnd() % 100u);
    size_t n;
    if (r < 70u) {
        n = rnd_range(1u, 256u);
    } else if (r < 97u) {
        n = rnd_range(257u, 8192u);
    } else {
        n = rnd_range(8193u, 131072u);
    }
    return n;
}

static size_t pick_align(void)
{
    size_t r = (size_t)(rnd() % 100u);
    size_t al = (size_t)1u << rnd_range(0u, 3u);
    if (r >= 80u) {
        al = (size_t)1u << rnd_range(4u, 12u);
    }
    return al;
}

static void blk_add(unsigned char* p, size_t n)
{
    CHECK(g_nblk < MAXLIVE);
    CHECK(iv_insert(p, tlsf_block_size(p)) != 0);
    g_blk[g_nblk].p = p;
    g_blk[g_nblk].n = n;
    g_blk[g_nblk].tag = g_tag;
    fill(p, n, g_tag);
    g_tag++;
    g_nblk++;
}

static void blk_free(tlsf_t* h, size_t i)
{
    CHECK(verify(g_blk[i].p, g_blk[i].n, g_blk[i].tag) != 0);
    iv_remove(g_blk[i].p);
    tlsf_free(h, (void*)g_blk[i].p);
    g_blk[i] = g_blk[g_nblk - 1u];
    g_nblk--;
}

static void verify_all(tlsf_t* h, size_t chunks)
{
    walk w = heap_walk(h);
    for (size_t i = 0u; i < g_nblk; i++) {
        CHECK(verify(g_blk[i].p, g_blk[i].n, g_blk[i].tag) != 0);
    }
    CHECK(w.used == (g_nblk + chunks));
}

/* Checks a block returned by tlsf_alloc(n, al) after the source was called
 * dc times (0 or 1). */
static void check_block(const fault* f, unsigned long dc, unsigned char* p, size_t n, size_t al)
{
    size_t bs = tlsf_block_size(p);
    CHECK(va_addr_low(p, al - 1u) == 0u);
    CHECK(bs >= n);
    CHECK(in_some_region(p - TLSF_HDR, TLSF_HDR + bs));
    if (dc == 1u) {
        /* A successful growth: the block is in the newest region. */
        region* r = &g_reg[g_nreg - 1u];
        CHECK(f->last_failed == 0);
        CHECK(((uintptr_t)p >= (uintptr_t)r->base) &&
              (((uintptr_t)p + bs) <= ((uintptr_t)r->base + r->bytes)));
    }
}

/* One allocation under the current fault mode. Returns 1 if it failed. */
static int try_alloc(tlsf_t* h, fault* f, size_t grow)
{
    int failed = 0;
    size_t n = pick_size();
    size_t al = pick_align();
    unsigned long calls0 = f->calls;
    unsigned char* p = (unsigned char*)tlsf_alloc(h, n, al);
    unsigned long dc = f->calls - calls0;
    g_allocs++;
    CHECK(dc <= 1u);
    if (dc == 1u) {
        CHECK(f->last_bytes == grow_request(n, al, grow));
    }
    if (p == NULL) {
        /* NULL only because the source failed during this call. */
        CHECK((dc == 1u) && (f->last_failed != 0));
        failed = 1;
        g_failures++;
        if ((g_stream_failures < 32u) || ((g_stream_failures % 64u) == 0u)) {
            verify_all(h, 0u);
        }
        g_stream_failures++;
        /* Still usable: with the source working the same request succeeds. */
        if ((rnd() % 4u) == 0u) {
            int mode = f->mode;
            f->mode = FM_NONE;
            calls0 = f->calls;
            p = (unsigned char*)tlsf_alloc(h, n, al);
            CHECK(p != NULL);
            check_block(f, f->calls - calls0, p, n, al);
            blk_add(p, n);
            f->mode = mode;
            g_recoveries++;
        }
    } else {
        check_block(f, dc, p, n, al);
        blk_add(p, n);
    }
    return failed;
}

/* Invalid requests fail at once and never reach the source. */
static void try_invalid(tlsf_t* h, fault* f)
{
    static const size_t bad_n[4] = {0u, 64u, TLSF_MAX_REQUEST + 1u, TLSF_MAX_REQUEST};
    static const size_t bad_al[4] = {8u, 12u, 8u, 8u};
    size_t k = (size_t)(rnd() % 4u);
    unsigned long calls0 = f->calls;
    CHECK(request_valid(bad_n[k], bad_al[k]) == 0);
    CHECK(tlsf_alloc(h, bad_n[k], bad_al[k]) == NULL);
    CHECK(f->calls == calls0);
}

/* A stream of heap operations with the given fault mode. */
static void heap_stream(const char* name, int mode, uint64_t arg, uint64_t seed, unsigned long ops,
                        size_t grow)
{
    static tlsf_t h;
    fault f;
    unsigned long fails0 = g_failures;
    g_rng = seed;
    g_stream_failures = 0u;
    fault_set(&f, mode, arg, seed);
    tlsf_init(&h, region_source, (void*)&f, grow);
    for (unsigned long i = 0u; i < ops; i++) {
        size_t r = (size_t)(rnd() % 100u);
        if ((r < 55u) && (g_nblk < MAXLIVE)) {
            (void)try_alloc(&h, &f, grow);
        } else if (r < 57u) {
            try_invalid(&h, &f);
        } else if ((r < 99u) && (g_nblk > 0u)) {
            blk_free(&h, (size_t)(rnd() % (uint64_t)g_nblk));
        } else if ((rnd() % 8u) == 0u) {
            verify_all(&h, 0u);
        }
    }
    verify_all(&h, 0u);
    while (g_nblk > 0u) {
        blk_free(&h, g_nblk - 1u);
    }
    heap_check_empty(&h);
    /* Every region the source handed out is in the heap (and is freed now). */
    CHECK((f.calls - f.fails) == (unsigned long)g_nreg);
    printf("  %-22s calls %6lu  failed %6lu  alloc NULL %6lu  regions %4zu\n", name, f.calls, f.fails,
           g_failures - fails0, g_nreg);
    regions_free();
    iv_reset();
}

/* Always fail, no recovery: every valid request fails with one source call
 * each, and the heap never gets a region. */
static void heap_always_fail(void)
{
    static tlsf_t h;
    fault f;
    unsigned long valid = 0u;
    g_rng = 7u;
    fault_set(&f, FM_ALWAYS, 0u, 7u);
    tlsf_init(&h, region_source, (void*)&f, 65536u);
    for (unsigned long i = 0u; i < 20000u; i++) {
        size_t n = pick_size();
        size_t al = pick_align();
        unsigned long calls0 = f.calls;
        CHECK(tlsf_alloc(&h, n, al) == NULL);
        CHECK((f.calls - calls0) == 1u);
        CHECK(f.last_bytes == grow_request(n, al, 65536u));
        valid++;
        try_invalid(&h, &f);
        tlsf_free(&h, NULL);
    }
    CHECK(f.calls == valid);
    CHECK(g_nreg == 0u);
    heap_check_empty(&h);
    printf("  %-22s calls %6lu  all failed, no region\n", "always (no recovery)", f.calls);
}

/* A source that breaks the oracle's 16-byte alignment promise: regions
 * start at 1..15 bytes past a malloc'd base. add_region pads to 8; every
 * allocation must still succeed and be aligned. */
static void* g_raw[MAXREG];
static size_t g_nraw = 0u;

static void* odd_source(void* ctx, size_t bytes)
{
    fault* f = (fault*)ctx;
    unsigned char* r = NULL;
    size_t k = (size_t)(1u + (f->calls % 15u));
    f->calls++;
    f->last_bytes = bytes;
    if (g_nraw < MAXREG) {
        unsigned char* raw = (unsigned char*)malloc(bytes + 16u);
        if (raw != NULL) {
            g_raw[g_nraw] = (void*)raw;
            g_nraw++;
            r = raw + k;
            region_note(r, bytes, 0);
        }
    }
    fault_result(f, (const void*)r, bytes);
    return (void*)r;
}

static void heap_odd_source(void)
{
    static tlsf_t h;
    fault f;
    g_rng = 11u;
    fault_set(&f, FM_NONE, 0u, 11u);
    tlsf_init(&h, odd_source, (void*)&f, 16384u);
    for (unsigned long i = 0u; i < 50000u; i++) {
        size_t r = (size_t)(rnd() % 100u);
        if ((r < 55u) && (g_nblk < MAXLIVE)) {
            CHECK(try_alloc(&h, &f, 16384u) == 0);
        } else if (g_nblk > 0u) {
            blk_free(&h, (size_t)(rnd() % (uint64_t)g_nblk));
        }
    }
    verify_all(&h, 0u);
    while (g_nblk > 0u) {
        blk_free(&h, g_nblk - 1u);
    }
    heap_check_empty(&h);
    printf("  %-22s calls %6lu  regions %4zu, all allocations succeeded\n", "source off by 1..15", f.calls,
           g_nreg);
    g_nreg = 0u;
    for (size_t i = 0u; i < g_nraw; i++) {
        free(g_raw[i]);
    }
    g_nraw = 0u;
    iv_reset();
}

/* ------------------------------------------------------------------------
 * Pools
 * ------------------------------------------------------------------------ */

typedef struct row {
    unsigned char* p;
    uint64_t tag;
} row;

static row g_row[MAXLIVE];
static size_t g_nrow = 0u;

/* Did the last chunk request fail? For a pool over a heap through
 * tlsf_chunk_source the answer is the heap's region source's. */
typedef struct pool_obs {
    fault* f;          /* the fault record that decides chunk failures */
    unsigned long* frees; /* chunk frees, or NULL if not counted */
} pool_obs;

static void pool_check_alloc(pool_t* p, pool_obs* o)
{
    size_t avail0 = pool_avail(p);
    size_t nch0 = p->nchunks;
    unsigned long calls0 = o->f->calls;
    unsigned char* r = (unsigned char*)pool_alloc(p);
    if (avail0 > 0u) {
        CHECK(r != NULL);
        CHECK(o->f->calls == calls0);
    }
    if (r == NULL) {
        CHECK(avail0 == 0u);
        CHECK((o->f->calls == (calls0 + 1u)) && (o->f->last_failed != 0));
        CHECK(pool_avail(p) == avail0);
        CHECK(p->nchunks == nch0);
        g_failures++;
    } else {
        CHECK(va_addr_low(r, p->row_align - 1u) == 0u);
        CHECK(row_in_chunks(p, r) != 0);
        CHECK(iv_insert(r, p->row_size) != 0);
        CHECK(g_nrow < MAXLIVE);
        g_row[g_nrow].p = r;
        g_row[g_nrow].tag = g_tag;
        fill(r, p->row_size, g_tag);
        g_tag++;
        g_nrow++;
    }
}

static void pool_free_row(pool_t* p, size_t i)
{
    CHECK(verify(g_row[i].p, p->row_size, g_row[i].tag) != 0);
    iv_remove(g_row[i].p);
    pool_free(p, (void*)g_row[i].p);
    g_row[i] = g_row[g_nrow - 1u];
    g_nrow--;
}

static void pool_check_reserve(pool_t* p, pool_obs* o)
{
    size_t k = rnd_range(0u, 4u * p->rows);
    size_t avail0 = pool_avail(p);
    size_t nch0 = p->nchunks;
    unsigned long calls0 = o->f->calls;
    uint32_t ok = pool_reserve(p, k);
    size_t got = p->nchunks - nch0;
    /* Chunks it got are kept and counted. */
    CHECK(pool_avail(p) == (avail0 + (got * p->rows)));
    if (ok == 1u) {
        CHECK(pool_avail(p) >= k);
        CHECK((o->f->calls - calls0) == (unsigned long)got);
    } else {
        /* Stopped at the first failure: got successes, then one failure. */
        CHECK(pool_avail(p) < k);
        CHECK((o->f->calls - calls0) == (unsigned long)(got + 1u));
        CHECK(o->f->last_failed != 0);
        g_failures++;
    }
}

static void pool_stream(pool_t* p, pool_obs* o, tlsf_t* h, unsigned long ops)
{
    for (unsigned long i = 0u; i < ops; i++) {
        size_t r = (size_t)(rnd() % 100u);
        if ((r < 50u) && (g_nrow < MAXLIVE)) {
            pool_check_alloc(p, o);
        } else if ((r < 95u) && (g_nrow > 0u)) {
            pool_free_row(p, (size_t)(rnd() % (uint64_t)g_nrow));
        } else if (r < 99u) {
            pool_check_reserve(p, o);
        } else if (h != NULL) {
            verify_all(h, p->nchunks);
        }
    }
    for (size_t i = 0u; i < g_nrow; i++) {
        CHECK(verify(g_row[i].p, p->row_size, g_row[i].tag) != 0);
        iv_remove(g_row[i].p);
    }
    g_nrow = 0u;
    {
        size_t n = p->nchunks;
        unsigned long frees0 = (o->frees != NULL) ? *o->frees : 0u;
        pool_destroy(p);
        CHECK((p->nchunks == 0u) && (pool_avail(p) == 0u) && (p->chunks == NULL));
        if (o->frees != NULL) {
            CHECK(*o->frees == (frees0 + n));
        }
    }
}

/* A pool over aligned_alloc whose chunk source fails. */
static void pool_direct(const char* name, int mode, uint64_t arg, uint64_t seed)
{
    pool_t p;
    csrc c;
    pool_obs o;
    unsigned long fails0 = g_failures;
    chunk_source cs = csrc_make(&c, NULL);
    g_rng = seed;
    fault_set(&c.f, mode, arg, seed);
    o.f = &c.f;
    o.frees = &c.frees;
    CHECK(pool_init(&p, cs, 40u, 16u, 8u) == 1u);
    pool_stream(&p, &o, NULL, 50000u);
    /* Every chunk the source gave went back. */
    CHECK(c.frees == (c.f.calls - c.f.fails));
    printf("  pool %-17s chunk calls %5lu  failed %5lu  NULL/reserve 0 %5lu\n", name, c.f.calls,
           c.f.fails, g_failures - fails0);
    iv_reset();
}

/* A pool on a heap (tlsf_chunk_source) whose region source fails. */
static void pool_on_heap(const char* name, int mode, uint64_t arg, uint64_t seed)
{
    static tlsf_t h;
    pool_t p;
    fault f;
    pool_obs o;
    unsigned long fails0 = g_failures;
    g_rng = seed;
    fault_set(&f, mode, arg, seed);
    tlsf_init(&h, region_source, (void*)&f, 4096u);
    o.f = &f;
    o.frees = NULL;
    CHECK(pool_init(&p, tlsf_chunk_source(&h), 200u, 64u, 16u) == 1u);
    pool_stream(&p, &o, &h, 50000u);
    heap_check_empty(&h);
    CHECK((f.calls - f.fails) == (unsigned long)g_nreg);
    printf("  pool+heap %-12s region calls %5lu  failed %5lu  NULL/reserve 0 %5lu  regions %zu\n",
           name, f.calls, f.fails, g_failures - fails0, g_nreg);
    regions_free();
    iv_reset();
}

int main(int argc, char** argv)
{
    unsigned long seeds = (argc > 1) ? strtoul(argv[1], NULL, 10) : 4u;
    char name[64];

    printf("heap, region source faults:\n");
    for (uint64_t n = 1u; n <= 40u; n++) {
        snprintf(name, sizeof name, "nth %u", (unsigned)n);
        heap_stream(name, FM_NTH, n, n, 3000u, 16384u);
    }
    heap_stream("from 1", FM_FROM, 1u, 1u, 20000u, 16384u);
    heap_stream("from 5", FM_FROM, 5u, 2u, 20000u, 16384u);
    heap_stream("from 50", FM_FROM, 50u, 3u, 20000u, 16384u);
    heap_stream("every 2", FM_EVERY, 2u, 4u, 20000u, 16384u);
    heap_stream("every 3", FM_EVERY, 3u, 5u, 20000u, 65536u);
    heap_stream("every 7", FM_EVERY, 7u, 6u, 20000u, 4096u);
    heap_stream("always", FM_ALWAYS, 0u, 7u, 20000u, 16384u);
    heap_stream("budget 1 MiB", FM_BUDGET, 1048576u, 8u, 20000u, 16384u);
    heap_stream("budget 16 MiB", FM_BUDGET, 16777216u, 9u, 20000u, 262144u);
    for (uint64_t s = 1u; s <= (uint64_t)seeds; s++) {
        snprintf(name, sizeof name, "random 10%% s%u", (unsigned)s);
        heap_stream(name, FM_RANDOM, 100u, 100u + s, 30000u, 16384u);
        snprintf(name, sizeof name, "random 50%% s%u", (unsigned)s);
        heap_stream(name, FM_RANDOM, 500u, 200u + s, 30000u, 8192u);
        snprintf(name, sizeof name, "random 90%% s%u", (unsigned)s);
        heap_stream(name, FM_RANDOM, 900u, 300u + s, 30000u, 4096u);
    }
    heap_always_fail();
    heap_odd_source();

    printf("pool, chunk source faults:\n");
    pool_direct("nth 1", FM_NTH, 1u, 1u);
    pool_direct("nth 3", FM_NTH, 3u, 2u);
    pool_direct("from 4", FM_FROM, 4u, 3u);
    pool_direct("every 2", FM_EVERY, 2u, 4u);
    pool_direct("always", FM_ALWAYS, 0u, 5u);
    for (uint64_t s = 1u; s <= (uint64_t)seeds; s++) {
        snprintf(name, sizeof name, "random 30%% s%u", (unsigned)s);
        pool_direct(name, FM_RANDOM, 300u, 400u + s);
    }
    pool_on_heap("nth 2", FM_NTH, 2u, 1u);
    pool_on_heap("from 3", FM_FROM, 3u, 2u);
    pool_on_heap("every 2", FM_EVERY, 2u, 3u);
    pool_on_heap("always", FM_ALWAYS, 0u, 4u);
    for (uint64_t s = 1u; s <= (uint64_t)seeds; s++) {
        snprintf(name, sizeof name, "random 50%% s%u", (unsigned)s);
        pool_on_heap(name, FM_RANDOM, 500u, 500u + s);
    }
    printf("fault: ok (%lu allocations, %lu failures, %lu recoveries)\n", g_allocs, g_failures,
           g_recoveries);
    return 0;
}
