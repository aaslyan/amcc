/* stress.c - long random streams over the heap and the pool.
 *
 *   stress [OPS [SEED]]      defaults: 200000 operations, seed 1
 *
 * Phase 1: a heap that grows from a malloc-backed region source (256 KiB
 * growth size), with six pools: five take chunks from the heap, one from
 * aligned_alloc. Operations: alloc, free and realloc-style moves (alloc,
 * copy, free) over sizes 1 B .. 1 MiB and alignments 1 .. 4096; pool alloc,
 * free, reserve and destroy.
 * Phase 2: the same over one fixed 4 MiB region with no source, where
 * allocation runs out and must fail cleanly; its pool uses
 * tlsf_chunk_source.
 *
 * Checked on every operation: fill patterns (content integrity), no overlap
 * between live blocks and rows, alignment, tlsf_block_size >= n, results in
 * the heap's regions, the documented results (success whenever the source
 * gives memory, at most one source call per allocation, a pool with avail > 0
 * allocates without its source, avail accounting, reserve). Every few
 * thousand operations: a full walk of the heap (headers, flags, coalescing,
 * free lists, bitmaps) and every pattern. At the end everything is freed and
 * every region must be a single free block again.
 */
#include "check.h"

#define MAXLIVE 4096u
#define NPOOL 6u

typedef struct live {
    unsigned char* p;
    size_t n;    /* bytes filled */
    size_t span; /* bytes owned: block size or row size */
    uint64_t tag;
    int pool;    /* -1: heap block; else pool index */
} live;

static live g_live[MAXLIVE];
static size_t g_nlive = 0u;
static uint64_t g_tag = 1u;

typedef struct tpool {
    pool_t p;
    csrc c;
    int heap_backed;
    int counted; /* chunk source is a csrc (calls counted) */
} tpool;

static tpool g_pool[NPOOL];
static size_t g_npool = 0u;

static unsigned long g_heap_null = 0u;
static unsigned long g_pool_null = 0u;

/* ------------------------------------------------------------------------ */

static size_t pick_size(size_t max)
{
    size_t r = (size_t)(rnd() % 100u);
    size_t n;
    if (r < 50u) {
        n = rnd_range(1u, 128u);
    } else if (r < 80u) {
        n = rnd_range(129u, 4096u);
    } else if (r < 99u) {
        n = rnd_range(4097u, 65536u);
    } else {
        n = rnd_range(65537u, 1048576u);
    }
    if (n > max) {
        n = rnd_range(1u, max);
    }
    return n;
}

static size_t pick_align(void)
{
    size_t r = (size_t)(rnd() % 100u);
    size_t al;
    if (r < 60u) {
        al = (size_t)1u << rnd_range(0u, 3u);
    } else if (r < 90u) {
        al = (size_t)1u << rnd_range(4u, 6u);
    } else {
        al = (size_t)1u << rnd_range(7u, 12u);
    }
    return al;
}

static void live_add(unsigned char* p, size_t n, size_t span, int pool)
{
    CHECK(g_nlive < MAXLIVE);
    g_live[g_nlive].p = p;
    g_live[g_nlive].n = n;
    g_live[g_nlive].span = span;
    g_live[g_nlive].tag = g_tag;
    g_live[g_nlive].pool = pool;
    fill(p, n, g_tag);
    g_tag++;
    g_nlive++;
}

static void live_drop(size_t i)
{
    g_live[i] = g_live[g_nlive - 1u];
    g_nlive--;
}

/* A random live entry of the given kind (heap: pool = -1), or MAXLIVE. */
static size_t live_pick(int heap)
{
    size_t r = MAXLIVE;
    if (g_nlive > 0u) {
        size_t start = (size_t)(rnd() % (uint64_t)g_nlive);
        for (size_t k = 0u; (k < g_nlive) && (r == MAXLIVE); k++) {
            size_t i = (start + k) % g_nlive;
            if ((heap != 0) == (g_live[i].pool < 0)) {
                r = i;
            }
        }
    }
    return r;
}

/* ------------------------------------------------------------------------
 * Heap operations. src: the heap's fault record, or NULL for no source.
 * ------------------------------------------------------------------------ */

/* Checks one tlsf_alloc result; returns the block size (0 for NULL). */
static size_t check_alloc(fault* src, unsigned long calls0, void* p, size_t n, size_t al)
{
    size_t bs = 0u;
    if (src != NULL) {
        unsigned long dc = src->calls - calls0;
        CHECK(dc <= 1u);
        if (p == NULL) {
            /* Fails only if the source failed. */
            CHECK((dc == 1u) && (src->last_failed != 0));
        }
    }
    if (p == NULL) {
        g_heap_null++;
    } else {
        bs = tlsf_block_size(p);
        CHECK(va_addr_low(p, al - 1u) == 0u);
        CHECK(bs >= n);
        CHECK((bs % TLSF_GRANULE) == 0u);
        CHECK(tlsf_is_free((unsigned char*)p - TLSF_HDR) == 0u);
        CHECK(in_some_region((unsigned char*)p - TLSF_HDR, TLSF_HDR + bs));
        CHECK(iv_insert(p, bs) != 0);
    }
    return bs;
}

static void op_heap_alloc(tlsf_t* h, fault* src, size_t max)
{
    size_t n = pick_size(max);
    size_t al = pick_align();
    unsigned long calls0 = (src != NULL) ? src->calls : 0u;
    void* p = tlsf_alloc(h, n, al);
    size_t bs = check_alloc(src, calls0, p, n, al);
    if (p != NULL) {
        live_add((unsigned char*)p, n, bs, -1);
    }
}

static void op_heap_free(tlsf_t* h)
{
    size_t i = live_pick(1);
    if (i != MAXLIVE) {
        CHECK(verify(g_live[i].p, g_live[i].n, g_live[i].tag) != 0);
        iv_remove(g_live[i].p);
        tlsf_free(h, (void*)g_live[i].p);
        live_drop(i);
    }
}

/* realloc as the API allows it: new block, copy, free the old one. */
static void op_heap_move(tlsf_t* h, fault* src, size_t max)
{
    size_t i = live_pick(1);
    if (i != MAXLIVE) {
        size_t n = pick_size(max);
        size_t al = pick_align();
        unsigned long calls0 = (src != NULL) ? src->calls : 0u;
        void* q = tlsf_alloc(h, n, al);
        size_t bs = check_alloc(src, calls0, q, n, al);
        if (q != NULL) {
            live old = g_live[i];
            size_t m = (old.n < n) ? old.n : n;
            CHECK(verify(old.p, old.n, old.tag) != 0);
            memcpy(q, (const void*)old.p, m);
            CHECK(verify((const unsigned char*)q, m, old.tag) != 0);
            iv_remove(old.p);
            tlsf_free(h, (void*)old.p);
            live_drop(i);
            live_add((unsigned char*)q, n, bs, -1);
        }
    }
}

/* ------------------------------------------------------------------------
 * Pool operations
 * ------------------------------------------------------------------------ */

static void op_pool_alloc(size_t k)
{
    tpool* t = &g_pool[k];
    size_t avail0 = pool_avail(&t->p);
    size_t nch0 = t->p.nchunks;
    unsigned long calls0 = t->c.f.calls;
    unsigned char* r = (unsigned char*)pool_alloc(&t->p);
    if (avail0 > 0u) {
        /* With rows available the pool succeeds without its source. */
        CHECK(r != NULL);
        CHECK(t->c.f.calls == calls0);
    }
    if (r == NULL) {
        g_pool_null++;
        CHECK(pool_avail(&t->p) == avail0);
        CHECK(t->p.nchunks == nch0);
    } else {
        CHECK(va_addr_low(r, t->p.row_align - 1u) == 0u);
        CHECK(row_in_chunks(&t->p, r) != 0);
        if (t->p.nchunks == (nch0 + 1u)) {
            CHECK(pool_avail(&t->p) == ((avail0 + t->p.rows) - 1u));
            if (t->heap_backed != 0) {
                unsigned char* c = t->p.chunks;
                CHECK(tlsf_is_free(c - TLSF_HDR) == 0u);
                CHECK(tlsf_block_size(c) >= ((t->p.rows * t->p.row_size) + 8u));
            }
        } else {
            CHECK(t->p.nchunks == nch0);
            CHECK(pool_avail(&t->p) == (avail0 - 1u));
        }
        CHECK(iv_insert(r, t->p.row_size) != 0);
        live_add(r, t->p.row_size, t->p.row_size, (int)k);
    }
}

static void op_pool_free(void)
{
    size_t i = live_pick(0);
    if (i != MAXLIVE) {
        tpool* t = &g_pool[(size_t)g_live[i].pool];
        size_t avail0 = pool_avail(&t->p);
        CHECK(verify(g_live[i].p, g_live[i].n, g_live[i].tag) != 0);
        iv_remove(g_live[i].p);
        pool_free(&t->p, (void*)g_live[i].p);
        CHECK(pool_avail(&t->p) == (avail0 + 1u));
        live_drop(i);
    }
}

static void op_pool_reserve(size_t k, int must_succeed)
{
    tpool* t = &g_pool[k];
    size_t want = rnd_range(0u, 3u * t->p.rows);
    size_t avail0 = pool_avail(&t->p);
    size_t nch0 = t->p.nchunks;
    uint32_t ok = pool_reserve(&t->p, want);
    if (want <= avail0) {
        CHECK(ok == 1u);
        CHECK(t->p.nchunks == nch0);
    }
    if (ok == 1u) {
        CHECK(pool_avail(&t->p) >= want);
    } else {
        CHECK(must_succeed == 0);
        g_pool_null++;
    }
    /* Chunks taken (before any failure) are kept and counted in avail. */
    CHECK(pool_avail(&t->p) == (avail0 + ((t->p.nchunks - nch0) * t->p.rows)));
}

/* Drop the pool's live rows (they die with it) and destroy it. */
static void op_pool_destroy(size_t k)
{
    tpool* t = &g_pool[k];
    unsigned long frees0 = t->c.frees;
    size_t nch = t->p.nchunks;
    size_t i = 0u;
    while (i < g_nlive) {
        if (g_live[i].pool == (int)k) {
            CHECK(verify(g_live[i].p, g_live[i].n, g_live[i].tag) != 0);
            iv_remove(g_live[i].p);
            live_drop(i);
        } else {
            i++;
        }
    }
    pool_destroy(&t->p);
    CHECK(t->p.nchunks == 0u);
    CHECK(pool_avail(&t->p) == 0u);
    CHECK(t->p.chunks == NULL);
    if (t->counted != 0) {
        CHECK(t->c.frees == (frees0 + nch));
    }
}

/* ------------------------------------------------------------------------
 * Whole-state checks
 * ------------------------------------------------------------------------ */

static void check_all(tlsf_t* h)
{
    size_t heap_blocks = 0u;
    size_t chunks = 0u;
    walk w = heap_walk(h);
    for (size_t i = 0u; i < g_nlive; i++) {
        CHECK(verify(g_live[i].p, g_live[i].n, g_live[i].tag) != 0);
        if (g_live[i].pool < 0) {
            heap_blocks++;
        }
    }
    for (size_t k = 0u; k < g_npool; k++) {
        if (g_pool[k].heap_backed != 0) {
            chunks += g_pool[k].p.nchunks;
        }
    }
    CHECK(w.used == (heap_blocks + chunks));
}

static void free_everything(tlsf_t* h)
{
    for (size_t k = 0u; k < g_npool; k++) {
        op_pool_destroy(k);
    }
    while (g_nlive > 0u) {
        size_t i = g_nlive - 1u;
        CHECK(g_live[i].pool < 0);
        CHECK(verify(g_live[i].p, g_live[i].n, g_live[i].tag) != 0);
        iv_remove(g_live[i].p);
        tlsf_free(h, (void*)g_live[i].p);
        live_drop(i);
    }
    CHECK(g_niv == 0u);
    heap_check_empty(h);
}

/* ------------------------------------------------------------------------
 * Documented API results
 * ------------------------------------------------------------------------ */

static void api_checks(void)
{
    static uint64_t bufw[512]; /* 8-aligned */
    unsigned char* buf = (unsigned char*)bufw;
    tlsf_t h;
    pool_t p;
    csrc c;
    fault f;
    chunk_source cs = csrc_make(&c, NULL);
    fault_set(&f, FM_NONE, 0u, 1u);
    tlsf_init(&h, region_source, (void*)&f, 65536u);
    /* Rejected requests fail without calling the source. */
    CHECK(tlsf_alloc(&h, 0u, 8u) == NULL);
    CHECK(tlsf_alloc(&h, 8u, 0u) == NULL);
    CHECK(tlsf_alloc(&h, 8u, 3u) == NULL);
    CHECK(tlsf_alloc(&h, 8u, 48u) == NULL);
    CHECK(tlsf_alloc(&h, TLSF_MAX_REQUEST + 1u, 1u) == NULL);
    CHECK(tlsf_alloc(&h, TLSF_MAX_REQUEST, 1u) == NULL);
    CHECK(tlsf_alloc(&h, TLSF_MAX_REQUEST - 64u, 128u) == NULL);
    CHECK(tlsf_alloc(&h, (size_t)-1, 8u) == NULL);
    CHECK(f.calls == 0u);
    tlsf_free(&h, NULL);
    /* add_region: NULL and too-large regions are refused, untouched. */
    CHECK(tlsf_add_region(&h, NULL, 4096u) == 0u);
    CHECK(tlsf_add_region(&h, (void*)buf, TLSF_MAX_REGION + 1u) == 0u);
    /* A region too small for a block is accepted and stays empty. */
    CHECK(tlsf_add_region(&h, (void*)(buf + 1), 47u) == 1u);
    region_note(buf + 1, 47u, 0);
    {
        walk w = heap_walk(&h);
        CHECK((w.used == 0u) && (w.free_blocks == 0u));
    }
    /* The smallest usable region holds one 16-byte block. */
    CHECK(tlsf_add_region(&h, (void*)(buf + 64), 48u) == 1u);
    region_note(buf + 64, 48u, 0);
    {
        walk w = heap_walk(&h);
        CHECK((w.free_blocks == 1u) && (w.free_bytes == 16u));
    }
    {
        unsigned long calls0 = f.calls;
        void* q = tlsf_alloc(&h, 16u, 8u);
        CHECK(q == (void*)(buf + 64 + 16));
        CHECK(f.calls == calls0);
        CHECK(tlsf_block_size(q) == 16u);
        tlsf_free(&h, q);
    }
    g_nreg = 0u;
    /* pool_init parameters. */
    CHECK(pool_init(&p, cs, 8u, 24u, 4u) == 0u);
    /* An alignment below 8 is raised to 8 before the power-of-two test, so
     * 3 is accepted as 8 (the comment in alloc.h says "a power of two"). */
    CHECK(pool_init(&p, cs, 8u, 3u, 4u) == 1u);
    CHECK(p.row_align == 8u);
    CHECK(pool_init(&p, cs, 8u, 8u, 0u) == 0u);
    CHECK(pool_init(&p, cs, TLSF_MAX_REQUEST + 1u, 8u, 1u) == 0u);
    CHECK(pool_init(&p, cs, 1024u, 8u, (TLSF_MAX_REQUEST / 1024u) + 1u) == 0u);
    CHECK(pool_alloc(&p) == NULL); /* a pool that failed init never allocates */
    CHECK(pool_reserve(&p, 1u) == 0u);
    CHECK(pool_reserve(&p, 0u) == 1u);
    CHECK(c.f.calls == 0u);
    /* row_size 0 and small sizes round up to max(8, align). */
    CHECK(pool_init(&p, cs, 0u, 1u, 4u) == 1u);
    CHECK((p.row_size == 8u) && (p.row_align == 8u));
    CHECK(pool_init(&p, cs, 20u, 16u, 4u) == 1u);
    CHECK((p.row_size == 32u) && (p.row_align == 16u));
    pool_free(&p, NULL);
    CHECK(pool_avail(&p) == 0u);
    /* Reserve then allocate: the next k allocations don't call the source. */
    CHECK(pool_reserve(&p, 10u) == 1u);
    CHECK((pool_avail(&p) == 12u) && (p.nchunks == 3u) && (c.f.calls == 3u));
    {
        void* rows[12];
        for (size_t i = 0u; i < 12u; i++) {
            rows[i] = pool_alloc(&p);
            CHECK(rows[i] != NULL);
        }
        CHECK(c.f.calls == 3u);
        CHECK(pool_avail(&p) == 0u);
        for (size_t i = 0u; i < 12u; i++) {
            pool_free(&p, rows[i]);
        }
    }
    pool_destroy(&p);
    CHECK(c.frees == 3u);
    /* A destroyed pool is empty and usable again. */
    CHECK(pool_alloc(&p) != NULL);
    pool_destroy(&p);
    CHECK(c.frees == 4u);
    regions_free();
}

/* ------------------------------------------------------------------------ */

static void pool_add(tlsf_t* heap, size_t row, size_t al, size_t rows, int counted)
{
    tpool* t = &g_pool[g_npool];
    chunk_source cs;
    if (counted != 0) {
        cs = csrc_make(&t->c, heap);
    } else {
        cs = tlsf_chunk_source(heap);
        fault_set(&t->c.f, FM_NONE, 0u, 1u);
        t->c.frees = 0u;
    }
    t->heap_backed = (heap != NULL) ? 1 : 0;
    t->counted = counted;
    CHECK(pool_init(&t->p, cs, row, al, rows) == 1u);
    g_npool++;
}

/* One random operation. src: heap's fault record or NULL. */
static void step(tlsf_t* h, fault* src, size_t max, int reserve_must_succeed)
{
    size_t r = (size_t)(rnd() % 100u);
    int full = (g_nlive >= (MAXLIVE - 8u)) ? 1 : 0;
    if (full != 0) {
        if ((r % 2u) == 0u) {
            op_heap_free(h);
        } else {
            op_pool_free();
        }
    } else if (r < 30u) {
        op_heap_alloc(h, src, max);
    } else if (r < 50u) {
        op_heap_free(h);
    } else if (r < 58u) {
        op_heap_move(h, src, max);
    } else if (r < 80u) {
        op_pool_alloc((size_t)(rnd() % (uint64_t)g_npool));
    } else if (r < 97u) {
        op_pool_free();
    } else if (r < 99u) {
        op_pool_reserve((size_t)(rnd() % (uint64_t)g_npool), reserve_must_succeed);
    } else if ((rnd() % 20u) == 0u) {
        op_pool_destroy((size_t)(rnd() % (uint64_t)g_npool));
    }
}

int main(int argc, char** argv)
{
    unsigned long ops = (argc > 1) ? strtoul(argv[1], NULL, 10) : 200000u;
    uint64_t seed = (argc > 2) ? (uint64_t)strtoull(argv[2], NULL, 10) : 1u;
    static tlsf_t heap;
    fault src;
    g_rng = seed;

    api_checks();

    /* Phase 1: growing heap, pools on it and one on aligned_alloc. */
    fault_set(&src, FM_NONE, 0u, seed);
    tlsf_init(&heap, region_source, (void*)&src, 262144u);
    g_npool = 0u;
    pool_add(&heap, 1u, 1u, 7u, 1);
    pool_add(&heap, 24u, 8u, 64u, 1);
    pool_add(&heap, 64u, 64u, 32u, 1);
    pool_add(&heap, 100u, 16u, 50u, 1);
    pool_add(&heap, 4096u, 4096u, 4u, 1);
    pool_add(NULL, 48u, 8u, 128u, 1);
    for (unsigned long i = 0u; i < ops; i++) {
        step(&heap, &src, 1048576u, 1);
        if ((i % 5000u) == 4999u) {
            check_all(&heap);
        }
    }
    check_all(&heap);
    free_everything(&heap);
    printf("stress phase 1: %lu ops, %zu regions, %lu source calls, %lu heap NULL, %lu pool NULL\n",
           ops, g_nreg, src.calls, g_heap_null, g_pool_null);
    CHECK(src.fails == 0u);
    CHECK(g_heap_null == 0u);
    CHECK(g_pool_null == 0u);
    regions_free();
    iv_reset();

    /* Phase 2: one fixed region, no source: allocation runs out. */
    {
        size_t bytes = 4u * 1024u * 1024u;
        unsigned char* mem = (unsigned char*)malloc(bytes);
        CHECK(mem != NULL);
        tlsf_init(&heap, NULL, NULL, 0u);
        CHECK(tlsf_add_region(&heap, (void*)(mem + 3), bytes - 3u) == 1u);
        region_note(mem + 3, bytes - 3u, 0);
        g_npool = 0u;
        g_heap_null = 0u;
        g_pool_null = 0u;
        pool_add(&heap, 24u, 8u, 64u, 0);
        pool_add(&heap, 64u, 64u, 32u, 0);
        pool_add(&heap, 512u, 128u, 16u, 0);
        for (unsigned long i = 0u; i < ops; i++) {
            step(&heap, NULL, 262144u, 0);
            if ((i % 5000u) == 4999u) {
                check_all(&heap);
            }
        }
        check_all(&heap);
        free_everything(&heap);
        printf("stress phase 2: %lu ops, fixed 4 MiB, %lu heap NULL, %lu pool NULL\n", ops,
               g_heap_null, g_pool_null);
        g_nreg = 0u;
        free((void*)mem);
    }
    iv_reset();
    printf("stress: ok\n");
    return 0;
}
