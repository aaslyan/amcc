/* check.h - shared by tests/stress.c and tests/fault.c.
 *
 * - CHECK: print the failed condition and abort.
 * - A small deterministic RNG (splitmix64).
 * - Fill patterns for content integrity.
 * - A sorted set of live intervals: no two live blocks or rows overlap.
 * - A region source and a chunk source that record what they hand out and
 *   can fail on demand (fault injection through alloc.h's own hooks:
 *   tlsf_source_fn and chunk_source).
 * - heap_walk: checks a heap against the block layout of docs/DESIGN.md
 *   section 3 (headers, flags, prev_phys, sentinels, coalescing, free lists,
 *   bitmaps), over the regions the test knows about.
 *
 * Test code, not part of the proof. Same style as alloc.h: explicit casts,
 * one return per function.
 */
#ifndef VALLOC_TESTS_CHECK_H
#define VALLOC_TESTS_CHECK_H

#include "../alloc.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline void check_fail(const char* file, int line, const char* what)
{
    fprintf(stderr, "%s:%d: check failed: %s\n", file, line, what);
    fflush(stderr);
    abort();
}

#define CHECK(c)                                   \
    do {                                           \
        if (!(c)) {                                \
            check_fail(__FILE__, __LINE__, #c);    \
        }                                          \
    } while (0)

/* ------------------------------------------------------------------------
 * RNG
 * ------------------------------------------------------------------------ */

static uint64_t g_rng = 1u;

static inline uint64_t rnd(void)
{
    uint64_t z;
    g_rng += 0x9e3779b97f4a7c15ull;
    z = g_rng;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

/* Uniform in [lo, hi]. */
static inline size_t rnd_range(size_t lo, size_t hi)
{
    return lo + (size_t)(rnd() % (uint64_t)(hi - lo + 1u));
}

/* ------------------------------------------------------------------------
 * Patterns
 * ------------------------------------------------------------------------ */

static inline unsigned char pat(uint64_t tag, size_t i)
{
    return (unsigned char)((tag * 167u) ^ (uint64_t)(i * 31u) ^ (uint64_t)(i >> 8));
}

static inline void fill(unsigned char* p, size_t n, uint64_t tag)
{
    for (size_t i = 0u; i < n; i++) {
        p[i] = pat(tag, i);
    }
}

static inline int verify(const unsigned char* p, size_t n, uint64_t tag)
{
    int ok = 1;
    for (size_t i = 0u; i < n; i++) {
        if (p[i] != pat(tag, i)) {
            ok = 0;
        }
    }
    return ok;
}

/* ------------------------------------------------------------------------
 * Live intervals [lo, hi), sorted by lo.
 * ------------------------------------------------------------------------ */

typedef struct ival {
    uintptr_t lo;
    uintptr_t hi;
} ival;

static ival* g_iv = NULL;
static size_t g_niv = 0u;
static size_t g_capiv = 0u;

/* First index with lo >= x. */
static inline size_t iv_lower(uintptr_t x)
{
    size_t a = 0u;
    size_t b = g_niv;
    while (a < b) {
        size_t m = a + (b - a) / 2u;
        if (g_iv[m].lo < x) {
            a = m + 1u;
        } else {
            b = m;
        }
    }
    return a;
}

/* 1 if [p, p + n) overlaps nothing live (and is now recorded), else 0. */
static inline int iv_insert(const void* p, size_t n)
{
    int ok = 1;
    uintptr_t lo = (uintptr_t)p;
    uintptr_t hi = lo + (uintptr_t)n;
    size_t k = iv_lower(lo);
    if ((k > 0u) && (g_iv[k - 1u].hi > lo)) {
        ok = 0;
    }
    if ((k < g_niv) && (g_iv[k].lo < hi)) {
        ok = 0;
    }
    if (ok != 0) {
        if (g_niv == g_capiv) {
            g_capiv = (g_capiv == 0u) ? 1024u : (g_capiv * 2u);
            g_iv = (ival*)realloc((void*)g_iv, g_capiv * sizeof(ival));
            CHECK(g_iv != NULL);
        }
        memmove((void*)&g_iv[k + 1u], (const void*)&g_iv[k], (g_niv - k) * sizeof(ival));
        g_iv[k].lo = lo;
        g_iv[k].hi = hi;
        g_niv++;
    }
    return ok;
}

static inline void iv_remove(const void* p)
{
    uintptr_t lo = (uintptr_t)p;
    size_t k = iv_lower(lo);
    CHECK((k < g_niv) && (g_iv[k].lo == lo));
    memmove((void*)&g_iv[k], (const void*)&g_iv[k + 1u], (g_niv - k - 1u) * sizeof(ival));
    g_niv--;
}

static inline void iv_reset(void)
{
    free((void*)g_iv);
    g_iv = NULL;
    g_niv = 0u;
    g_capiv = 0u;
}

/* ------------------------------------------------------------------------
 * Regions the test knows about (from the source or added directly).
 * ------------------------------------------------------------------------ */

#define MAXREG 65536u

typedef struct region {
    unsigned char* base;
    size_t bytes;
    int owned; /* 1: malloc'd by the source, freed by regions_free */
} region;

static region g_reg[MAXREG];
static size_t g_nreg = 0u;

static inline void region_note(unsigned char* base, size_t bytes, int owned)
{
    CHECK(g_nreg < MAXREG);
    g_reg[g_nreg].base = base;
    g_reg[g_nreg].bytes = bytes;
    g_reg[g_nreg].owned = owned;
    g_nreg++;
}

/* 1 if [p, p + n) lies inside one known region. */
static inline int in_some_region(const void* p, size_t n)
{
    int ok = 0;
    uintptr_t lo = (uintptr_t)p;
    for (size_t i = 0u; i < g_nreg; i++) {
        uintptr_t b = (uintptr_t)g_reg[i].base;
        if ((lo >= b) && ((lo + (uintptr_t)n) <= (b + (uintptr_t)g_reg[i].bytes))) {
            ok = 1;
        }
    }
    return ok;
}

static inline void regions_free(void)
{
    for (size_t i = 0u; i < g_nreg; i++) {
        if (g_reg[i].owned != 0) {
            free((void*)g_reg[i].base);
        }
    }
    g_nreg = 0u;
}

/* ------------------------------------------------------------------------
 * Region source with fault injection.
 * ------------------------------------------------------------------------ */

enum fault_mode {
    FM_NONE = 0,   /* never fail (unless malloc does) */
    FM_NTH,        /* fail call number arg (1-based) only */
    FM_FROM,       /* fail every call from number arg on */
    FM_EVERY,      /* fail every arg-th call */
    FM_RANDOM,     /* fail with probability arg / 1000 */
    FM_ALWAYS,     /* fail every call */
    FM_BUDGET      /* fail once the total handed out would exceed arg bytes */
};

typedef struct fault {
    int mode;
    uint64_t arg;
    uint64_t rng;
    unsigned long calls;
    unsigned long fails;
    int last_failed;
    size_t last_bytes;
    size_t total;
} fault;

static inline void fault_set(fault* f, int mode, uint64_t arg, uint64_t seed)
{
    f->mode = mode;
    f->arg = arg;
    f->rng = seed;
    f->calls = 0u;
    f->fails = 0u;
    f->last_failed = 0;
    f->last_bytes = 0u;
    f->total = 0u;
}

/* Counts the call; 1 if this call must fail. */
static inline int fault_decide(fault* f, size_t bytes)
{
    int fail = 0;
    f->calls++;
    f->last_bytes = bytes;
    if (f->mode == FM_NTH) {
        fail = (f->calls == (unsigned long)f->arg) ? 1 : 0;
    } else if (f->mode == FM_FROM) {
        fail = (f->calls >= (unsigned long)f->arg) ? 1 : 0;
    } else if (f->mode == FM_EVERY) {
        fail = ((f->calls % (unsigned long)f->arg) == 0u) ? 1 : 0;
    } else if (f->mode == FM_RANDOM) {
        f->rng = f->rng * 6364136223846793005ull + 1442695040888963407ull;
        fail = (((f->rng >> 33) % 1000u) < f->arg) ? 1 : 0;
    } else if (f->mode == FM_ALWAYS) {
        fail = 1;
    } else if (f->mode == FM_BUDGET) {
        fail = ((f->total + bytes) > (size_t)f->arg) ? 1 : 0;
    }
    return fail;
}

static inline void fault_result(fault* f, const void* r, size_t bytes)
{
    if (r == NULL) {
        f->fails++;
        f->last_failed = 1;
    } else {
        f->last_failed = 0;
        f->total += bytes;
    }
}

/* tlsf_source_fn: ctx is a fault*. Memory from malloc, recorded. */
static inline void* region_source(void* ctx, size_t bytes)
{
    fault* f = (fault*)ctx;
    void* r = NULL;
    if (fault_decide(f, bytes) == 0) {
        r = malloc(bytes);
        if (r != NULL) {
            region_note((unsigned char*)r, bytes, 1);
        }
    }
    fault_result(f, r, bytes);
    return r;
}

/* ------------------------------------------------------------------------
 * Chunk source with fault injection: forwards to a heap, or to
 * aligned_alloc when heap is NULL. Counts calls.
 * ------------------------------------------------------------------------ */

typedef struct csrc {
    tlsf_t* heap;
    fault f;
    unsigned long frees;
} csrc;

static inline void* csrc_alloc(void* ctx, size_t bytes, size_t align)
{
    csrc* c = (csrc*)ctx;
    void* r = NULL;
    if (fault_decide(&c->f, bytes) == 0) {
        if (c->heap != NULL) {
            r = tlsf_alloc(c->heap, bytes, align);
        } else {
            r = aligned_alloc(align, ((bytes + align - 1u) / align) * align);
        }
    }
    fault_result(&c->f, r, bytes);
    return r;
}

static inline void csrc_free(void* ctx, void* p)
{
    csrc* c = (csrc*)ctx;
    c->frees++;
    if (c->heap != NULL) {
        tlsf_free(c->heap, p);
    } else {
        free(p);
    }
}

static inline chunk_source csrc_make(csrc* c, tlsf_t* heap)
{
    chunk_source s;
    c->heap = heap;
    fault_set(&c->f, FM_NONE, 0u, 1u);
    c->frees = 0u;
    s.alloc = csrc_alloc;
    s.free = csrc_free;
    s.ctx = (void*)c;
    return s;
}

/* ------------------------------------------------------------------------
 * Heap walk
 * ------------------------------------------------------------------------ */

typedef struct walk {
    size_t used;
    size_t free_blocks;
    size_t free_bytes;
    size_t regions_usable;
    size_t regions_single_free; /* regions that are one free block */
} walk;

/* Checks every known region and every free list of h. */
static inline walk heap_walk(tlsf_t* h)
{
    walk w;
    size_t listed = 0u;
    w.used = 0u;
    w.free_blocks = 0u;
    w.free_bytes = 0u;
    w.regions_usable = 0u;
    w.regions_single_free = 0u;
    for (size_t i = 0u; i < g_nreg; i++) {
        unsigned char* base = g_reg[i].base;
        size_t bytes = g_reg[i].bytes;
        size_t pad = (TLSF_GRANULE - va_addr_low(base, TLSF_GRANULE - 1u)) & (TLSF_GRANULE - 1u);
        if (bytes >= (pad + 48u)) {
            unsigned char* first = base + pad;
            unsigned char* end = first + (((bytes - pad) & ~(TLSF_GRANULE - 1u)) - TLSF_HDR);
            unsigned char* b = first;
            unsigned char* prev = NULL;
            size_t prev_free = 0u;
            size_t nblocks = 0u;
            size_t limit = (bytes / 32u) + 2u;
            int done = 0;
            w.regions_usable++;
            for (size_t k = 0u; (k < limit) && (done == 0); k++) {
                size_t s = tlsf_size(b);
                CHECK(va_ldp(b, TLSF_OFF_PREV) == prev);
                CHECK(((tlsf_is_prev_free(b) != 0u) ? 1u : 0u) == prev_free);
                if (s == 0u) {
                    CHECK(b == end);
                    CHECK(tlsf_is_free(b) == 0u);
                    done = 1;
                } else {
                    CHECK((s % TLSF_GRANULE) == 0u);
                    CHECK(s >= TLSF_BLOCK_MIN);
                    CHECK((b + TLSF_HDR + s) <= end);
                    nblocks++;
                    if (tlsf_is_free(b) != 0u) {
                        CHECK(prev_free == 0u); /* coalesced: no two free neighbours */
                        w.free_blocks++;
                        w.free_bytes += s;
                        prev_free = 1u;
                    } else {
                        w.used++;
                        prev_free = 0u;
                    }
                    prev = b;
                    b = tlsf_next(b);
                }
            }
            CHECK(done != 0);
            if ((nblocks == 1u) && (tlsf_is_free(first) != 0u)) {
                w.regions_single_free++;
            }
        }
    }
    /* Free lists and bitmaps. */
    for (uint32_t fl = 0u; fl < TLSF_FL_COUNT; fl++) {
        CHECK(((h->fl_bitmap >> fl) & 1u) == ((h->sl_bitmap[fl] != 0u) ? 1u : 0u));
        for (uint32_t sl = 0u; sl < TLSF_SL_COUNT; sl++) {
            uint32_t ci = (fl * TLSF_SL_COUNT) + sl;
            unsigned char* b = h->heads[ci];
            unsigned char* back = NULL;
            CHECK(((h->sl_bitmap[fl] >> sl) & 1u) == ((b != NULL) ? 1u : 0u));
            for (size_t k = 0u; (k <= w.free_blocks) && (b != NULL); k++) {
                CHECK(in_some_region(b, TLSF_HDR + TLSF_BLOCK_MIN));
                CHECK(tlsf_is_free(b) != 0u);
                CHECK(tlsf_insert_class(tlsf_size(b)) == ci);
                CHECK(va_ldp(b, TLSF_OFF_PREVF) == back);
                listed++;
                back = b;
                b = va_ldp(b, TLSF_OFF_NEXTF);
            }
            CHECK(b == NULL);
        }
    }
    CHECK(listed == w.free_blocks);
    return w;
}

/* Every known usable region is a single free block again. */
static inline void heap_check_empty(tlsf_t* h)
{
    walk w = heap_walk(h);
    CHECK(w.used == 0u);
    CHECK(w.regions_single_free == w.regions_usable);
}

/* The region source's growth request for (n, al), docs/DESIGN.md 3a. */
static inline size_t grow_request(size_t n, size_t al, size_t grow_bytes)
{
    size_t s = tlsf_adjust(n);
    size_t t = (al > TLSF_GRANULE) ? ((s + al) + 24u) : s;
    size_t bytes = (t + (t >> 5u)) + 64u;
    if (bytes < grow_bytes) {
        bytes = grow_bytes;
    }
    if (bytes > TLSF_MAX_REGION) {
        bytes = TLSF_MAX_REGION;
    }
    return bytes;
}

/* 1 if (n, al) is a request tlsf_alloc accepts at all. */
static inline int request_valid(size_t n, size_t al)
{
    return ((n != 0u) && (al != 0u) && ((al & (al - 1u)) == 0u) && (n <= TLSF_MAX_REQUEST) &&
            (al <= (TLSF_MAX_REQUEST - n)))
               ? 1
               : 0;
}

/* 1 if row lies on a row boundary inside one of p's chunks. */
static inline int row_in_chunks(pool_t* p, const unsigned char* row)
{
    int ok = 0;
    unsigned char* c = p->chunks;
    size_t span = p->rows * p->row_size;
    for (size_t i = 0u; i < p->nchunks; i++) {
        uintptr_t lo = (uintptr_t)c;
        uintptr_t r = (uintptr_t)row;
        if ((r >= lo) && (r < (lo + (uintptr_t)span)) && (((r - lo) % (uintptr_t)p->row_size) == 0u)) {
            ok = 1;
        }
        c = va_ldp(c, span);
    }
    return ok;
}

#endif /* VALLOC_TESTS_CHECK_H */
