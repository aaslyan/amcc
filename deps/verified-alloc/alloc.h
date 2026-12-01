/* alloc.h - a TLSF heap and a fixed-size pool, plain C11, one header.
 *
 * TLSF after Masmano et al. (ECRTS 2004) and Conte, ported from
 * tlsf-allocator (tlsf.hpp, pool.hpp). Proved against the laws in
 * Valloc/Contract.lean; see docs/DESIGN.md for the layout and the
 * algorithm, docs/TRUSTED.md for what is assumed.
 *
 * Style: unsigned arithmetic only, shift counts below the width, pointer
 * arithmetic only inside one region, no unbounded loops, one return per
 * function. Memory words are read and written through the primitives
 * below, never through struct pointers.
 *
 * Not thread-safe: one heap per thread, or a lock around it.
 */
#ifndef VALLOC_ALLOC_H
#define VALLOC_ALLOC_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
#define VA_STATIC_ASSERT static_assert
#define VA_ALIGNOF(T) alignof(T)
#else
#define VA_STATIC_ASSERT _Static_assert
#define VA_ALIGNOF(T) _Alignof(T)
#endif

VA_STATIC_ASSERT(sizeof(size_t) == 8, "alloc.h needs a 64-bit size_t");
VA_STATIC_ASSERT(sizeof(void*) == 8, "alloc.h needs 64-bit pointers");
VA_STATIC_ASSERT(sizeof(uintptr_t) == 8, "alloc.h needs a 64-bit uintptr_t");
VA_STATIC_ASSERT(sizeof(unsigned long) == 8, "alloc.h needs a 64-bit unsigned long");

/* ------------------------------------------------------------------------
 * Parameters (docs/DESIGN.md section 2)
 * ------------------------------------------------------------------------ */

/* 32-bit constants end in u, 64-bit (size_t) ones in ul. */
#define TLSF_SL_LOG2     5u
#define TLSF_SL_COUNT    32u
#define TLSF_FL_SHIFT    7u
#define TLSF_FL_COUNT    24u
#define TLSF_CLASSES     768u                 /* TLSF_FL_COUNT * TLSF_SL_COUNT */
#define TLSF_NONE        768u
#define TLSF_SMALL       128ul
#define TLSF_HDR         16ul
#define TLSF_BLOCK_MIN   16ul
#define TLSF_GRANULE     8ul
#define TLSF_MAX_REGION  1073741824ul        /* 2^30 */
#define TLSF_MAX_REQUEST 1073741824ul
#define TLSF_FREE_BIT    1ul
#define TLSF_PREV_BIT    2ul
#define TLSF_FLAG_BITS   3ul

/* Header word offsets. */
#define TLSF_OFF_PREV    0ul
#define TLSF_OFF_SIZE    8ul
#define TLSF_OFF_NEXTF   16ul
#define TLSF_OFF_PREVF   24ul

/* ------------------------------------------------------------------------
 * Types
 * ------------------------------------------------------------------------ */

typedef void* (*tlsf_source_fn)(void* ctx, size_t bytes);

typedef struct tlsf_heap {
    uint32_t fl_bitmap;
    uint32_t sl_bitmap[TLSF_FL_COUNT];
    unsigned char* heads[TLSF_CLASSES];
    tlsf_source_fn src;
    void* src_ctx;
    size_t grow_bytes;
} tlsf_t;

typedef struct chunk_source {
    void* (*alloc)(void* ctx, size_t bytes, size_t align);
    void (*free)(void* ctx, void* p);
    void* ctx;
} chunk_source;

typedef struct va_pool {
    chunk_source src;
    unsigned char* free_head;
    unsigned char* cur;
    size_t next;
    unsigned char* chunks;
    size_t nchunks;
    size_t row_size;
    size_t row_align;
    size_t rows;
} pool_t;

/* ------------------------------------------------------------------------
 * Primitives: the semantics treats these as single steps (docs/DESIGN.md
 * section 4). memcpy makes every access defined whatever the declared type
 * of the storage, and compiles to one load or store.
 * ------------------------------------------------------------------------ */

static inline size_t va_ld(const unsigned char* p, size_t off)
{
    size_t v;
    memcpy(&v, p + off, sizeof v);
    return v;
}

static inline void va_st(unsigned char* p, size_t off, size_t v)
{
    memcpy(p + off, &v, sizeof v);
}

static inline unsigned char* va_ldp(const unsigned char* p, size_t off)
{
    unsigned char* v;
    memcpy(&v, p + off, sizeof v);
    return v;
}

static inline void va_stp(unsigned char* p, size_t off, unsigned char* v)
{
    memcpy(p + off, &v, sizeof v);
}

/* Low bits of an address: (uintptr_t)p & mask. */
static inline size_t va_addr_low(const void* p, size_t mask)
{
    return (size_t)((uintptr_t)p & (uintptr_t)mask);
}

/* Index of the highest set bit; x != 0. */
static inline uint32_t va_fls(size_t x)
{
#if defined(__GNUC__)
    return 63u - (uint32_t)__builtin_clzll((unsigned long long)x);
#else
    uint32_t bit = 0u;
    if ((x >> 32) != 0u) { x >>= 32; bit += 32u; }
    if ((x >> 16) != 0u) { x >>= 16; bit += 16u; }
    if ((x >> 8) != 0u) { x >>= 8; bit += 8u; }
    if ((x >> 4) != 0u) { x >>= 4; bit += 4u; }
    if ((x >> 2) != 0u) { x >>= 2; bit += 2u; }
    if ((x >> 1) != 0u) { bit += 1u; }
    return bit;
#endif
}

/* Index of the lowest set bit; x != 0. */
static inline uint32_t va_ffs(uint32_t x)
{
#if defined(__GNUC__)
    return (uint32_t)__builtin_ctz(x);
#else
    uint32_t bit = 0u;
    if ((x & 0xffffu) == 0u) { x >>= 16; bit += 16u; }
    if ((x & 0xffu) == 0u) { x >>= 8; bit += 8u; }
    if ((x & 0xfu) == 0u) { x >>= 4; bit += 4u; }
    if ((x & 0x3u) == 0u) { x >>= 2; bit += 2u; }
    if ((x & 0x1u) == 0u) { bit += 1u; }
    return bit;
#endif
}

/* BEGIN GENERATED */

/* ------------------------------------------------------------------------
 * Block headers
 * ------------------------------------------------------------------------ */

static inline size_t tlsf_size(unsigned char* b)
{
    return va_ld(b, TLSF_OFF_SIZE) & ~TLSF_FLAG_BITS;
}

static inline size_t tlsf_is_free(unsigned char* b)
{
    return va_ld(b, TLSF_OFF_SIZE) & TLSF_FREE_BIT;
}

static inline size_t tlsf_is_prev_free(unsigned char* b)
{
    return va_ld(b, TLSF_OFF_SIZE) & TLSF_PREV_BIT;
}

static inline unsigned char* tlsf_next(unsigned char* b)
{
    return b + (TLSF_HDR + tlsf_size(b));
}

static inline void tlsf_set_size(unsigned char* b, size_t s)
{
    va_st(b, TLSF_OFF_SIZE, s | (va_ld(b, TLSF_OFF_SIZE) & TLSF_FLAG_BITS));
}

static inline void tlsf_set_bits(unsigned char* b, size_t bits)
{
    va_st(b, TLSF_OFF_SIZE, va_ld(b, TLSF_OFF_SIZE) | bits);
}

static inline void tlsf_clear_bits(unsigned char* b, size_t bits)
{
    va_st(b, TLSF_OFF_SIZE, va_ld(b, TLSF_OFF_SIZE) & ~bits);
}

static inline void tlsf_mark_free(unsigned char* b)
{
    tlsf_set_bits(tlsf_next(b), TLSF_PREV_BIT);
    tlsf_set_bits(b, TLSF_FREE_BIT);
}

static inline void tlsf_mark_used(unsigned char* b)
{
    tlsf_clear_bits(tlsf_next(b), TLSF_PREV_BIT);
    tlsf_clear_bits(b, TLSF_FREE_BIT);
}

/* ------------------------------------------------------------------------
 * Size classes
 * ------------------------------------------------------------------------ */

/* The class of a free block of s bytes: fl * 32 + sl. */
static inline uint32_t tlsf_insert_class(size_t s)
{
    return (s < TLSF_SMALL) ? (uint32_t)(s / 4ul) : (((va_fls(s) - (TLSF_FL_SHIFT - 1u)) * TLSF_SL_COUNT) + ((uint32_t)(s >> (va_fls(s) - TLSF_SL_LOG2)) ^ TLSF_SL_COUNT));
}

/* The class a search for s bytes starts from: s rounded up to a class boundary. */
static inline uint32_t tlsf_search_class(size_t s)
{
    return tlsf_insert_class((s >= TLSF_SMALL) ? (s + ((1ul << (va_fls(s) - TLSF_SL_LOG2)) - 1ul)) : s);
}

/* ci < TLSF_CLASSES. The first non-empty class at or above ci, or TLSF_NONE. */
static inline uint32_t tlsf_search(tlsf_t* h, uint32_t ci)
{
    uint32_t r = TLSF_NONE;
    uint32_t fl = ci / TLSF_SL_COUNT;
    uint32_t m = h->sl_bitmap[fl] & (~0u << (ci % TLSF_SL_COUNT));
    if (m == 0u) {
        uint32_t f = h->fl_bitmap & (~0u << (fl + 1u));
        if (f != 0u) {
            fl = va_ffs(f);
            m = h->sl_bitmap[fl];
        }
    }
    if (m != 0u) {
        r = (fl * TLSF_SL_COUNT) + va_ffs(m);
    }
    return r;
}

/* ------------------------------------------------------------------------
 * Free lists
 * ------------------------------------------------------------------------ */

static inline void tlsf_unlink(tlsf_t* h, unsigned char* b, uint32_t ci)
{
    unsigned char* p = va_ldp(b, TLSF_OFF_PREVF);
    unsigned char* n = va_ldp(b, TLSF_OFF_NEXTF);
    if (n != NULL) {
        va_stp(n, TLSF_OFF_PREVF, p);
    }
    if (p != NULL) {
        va_stp(p, TLSF_OFF_NEXTF, n);
    }
    if (h->heads[ci] == b) {
        h->heads[ci] = n;
        if (n == NULL) {
            uint32_t fl = ci / TLSF_SL_COUNT;
            h->sl_bitmap[fl] = h->sl_bitmap[fl] & ~(1u << (ci % TLSF_SL_COUNT));
            if (h->sl_bitmap[fl] == 0u) {
                h->fl_bitmap = h->fl_bitmap & ~(1u << fl);
            }
        }
    }
}

static inline void tlsf_link(tlsf_t* h, unsigned char* b, uint32_t ci)
{
    unsigned char* c = h->heads[ci];
    uint32_t fl = ci / TLSF_SL_COUNT;
    va_stp(b, TLSF_OFF_NEXTF, c);
    va_stp(b, TLSF_OFF_PREVF, NULL);
    if (c != NULL) {
        va_stp(c, TLSF_OFF_PREVF, b);
    }
    h->heads[ci] = b;
    h->fl_bitmap = h->fl_bitmap | (1u << fl);
    h->sl_bitmap[fl] = h->sl_bitmap[fl] | (1u << (ci % TLSF_SL_COUNT));
}

static inline void tlsf_remove(tlsf_t* h, unsigned char* b)
{
    tlsf_unlink(h, b, tlsf_insert_class(tlsf_size(b)));
}

static inline void tlsf_insert(tlsf_t* h, unsigned char* b)
{
    tlsf_link(h, b, tlsf_insert_class(tlsf_size(b)));
}

/* ------------------------------------------------------------------------
 * Split and merge
 * ------------------------------------------------------------------------ */

/* b is free, unlinked, size(b) >= gap + 16; gap >= 32. Returns the block
 * at b + gap; b keeps gap - 16 bytes and goes back on its free list.
 */
static inline unsigned char* tlsf_trim_leading(tlsf_t* h, unsigned char* b, size_t gap)
{
    unsigned char* r = b + gap;
    va_st(r, TLSF_OFF_SIZE, ((tlsf_size(b) - gap) | TLSF_FREE_BIT) | TLSF_PREV_BIT);
    va_stp(r, TLSF_OFF_PREV, b);
    tlsf_set_size(b, gap - TLSF_HDR);
    va_stp(tlsf_next(r), TLSF_OFF_PREV, r);
    tlsf_insert(h, b);
    return r;
}

/* b is free and unlinked; split off what lies beyond s bytes if it can
 * hold a block.
 */
static inline void tlsf_trim_trailing(tlsf_t* h, unsigned char* b, size_t s)
{
    if (tlsf_size(b) >= ((s + TLSF_HDR) + TLSF_BLOCK_MIN)) {
        unsigned char* r = b + (TLSF_HDR + s);
        va_st(r, TLSF_OFF_SIZE, (tlsf_size(b) - (s + TLSF_HDR)) | TLSF_FREE_BIT);
        va_stp(r, TLSF_OFF_PREV, b);
        tlsf_set_size(b, s);
        va_stp(tlsf_next(r), TLSF_OFF_PREV, r);
        tlsf_insert(h, r);
    }
}

/* p is the physical predecessor of b; both free. p takes b's bytes. */
static inline void tlsf_absorb(unsigned char* p, unsigned char* b)
{
    tlsf_set_size(p, (tlsf_size(p) + tlsf_size(b)) + TLSF_HDR);
    va_stp(tlsf_next(p), TLSF_OFF_PREV, p);
}

/* ------------------------------------------------------------------------
 * Regions
 * ------------------------------------------------------------------------ */

static inline uint32_t tlsf_add_region(tlsf_t* h, void* mem, size_t bytes)
{
    uint32_t ok = 0u;
    if ((mem != NULL) && (bytes <= TLSF_MAX_REGION)) {
        size_t pad = (TLSF_GRANULE - va_addr_low(mem, TLSF_GRANULE - 1ul)) & (TLSF_GRANULE - 1ul);
        if (bytes >= (pad + ((TLSF_HDR + TLSF_BLOCK_MIN) + TLSF_HDR))) {
            unsigned char* b = (unsigned char*)mem + pad;
            size_t s = ((bytes - pad) & ~(TLSF_GRANULE - 1ul)) - (TLSF_HDR + TLSF_HDR);
            unsigned char* e = b + (TLSF_HDR + s);
            va_stp(b, TLSF_OFF_PREV, NULL);
            va_st(b, TLSF_OFF_SIZE, s | TLSF_FREE_BIT);
            va_stp(e, TLSF_OFF_PREV, b);
            va_st(e, TLSF_OFF_SIZE, TLSF_PREV_BIT);
            tlsf_insert(h, b);
        }
        ok = 1u;
    }
    return ok;
}

/* ------------------------------------------------------------------------
 * Allocate and free
 * ------------------------------------------------------------------------ */

static inline size_t tlsf_adjust(size_t n)
{
    return (((n + 7ul) & ~7ul) < TLSF_BLOCK_MIN) ? TLSF_BLOCK_MIN : ((n + 7ul) & ~7ul);
}

/* One attempt over the current regions. s = adjust(n), t = need(n, al). */
static inline unsigned char* tlsf_fit(tlsf_t* h, size_t s, size_t t, size_t al)
{
    unsigned char* res = NULL;
    uint32_t ci = tlsf_search_class(t);
    if (ci < TLSF_CLASSES) {
        uint32_t f = tlsf_search(h, ci);
        if (f != TLSF_NONE) {
            unsigned char* b = h->heads[f];
            tlsf_unlink(h, b, f);
            if (al > TLSF_GRANULE) {
                size_t m = al - 1ul;
                size_t gap = 32ul + ((al - ((va_addr_low(b + TLSF_HDR, m) + 32ul) & m)) & m);
                b = tlsf_trim_leading(h, b, gap);
            }
            tlsf_trim_trailing(h, b, s);
            tlsf_mark_used(b);
            res = b + TLSF_HDR;
        }
    }
    return res;
}

/* Ask the region source for a region that holds a request of t bytes. */
static inline uint32_t tlsf_grow(tlsf_t* h, size_t t)
{
    uint32_t ok = 0u;
    size_t bytes = (t + (t >> 5u)) + 64ul;
    if (bytes < h->grow_bytes) {
        bytes = h->grow_bytes;
    }
    if (bytes > TLSF_MAX_REGION) {
        bytes = TLSF_MAX_REGION;
    }
    void* mem = h->src(h->src_ctx, bytes);
    if (mem != NULL) {
        ok = tlsf_add_region(h, mem, bytes);
    }
    return ok;
}

/* n bytes aligned to al (a power of two). NULL on failure. */
static inline void* tlsf_alloc(tlsf_t* h, size_t n, size_t al)
{
    unsigned char* res = NULL;
    if (((((n != 0ul) && (al != 0ul)) && ((al & (al - 1ul)) == 0ul)) && (n <= TLSF_MAX_REQUEST)) && (al <= (TLSF_MAX_REQUEST - n))) {
        size_t s = tlsf_adjust(n);
        size_t t = (al > TLSF_GRANULE) ? ((s + al) + 24ul) : s;
        res = tlsf_fit(h, s, t, al);
        if ((res == NULL) && (h->src != NULL)) {
            uint32_t g = tlsf_grow(h, t);
            if (g != 0u) {
                res = tlsf_fit(h, s, t, al);
            }
        }
    }
    return res;
}

/* Merge a block being freed with the previous block if that is free.
 * Returns the merged block.
 */
static inline unsigned char* tlsf_merge_prev(tlsf_t* h, unsigned char* b)
{
    unsigned char* r = b;
    if (tlsf_is_prev_free(b) != 0ul) {
        unsigned char* q = va_ldp(b, TLSF_OFF_PREV);
        tlsf_remove(h, q);
        tlsf_absorb(q, b);
        r = q;
    }
    return r;
}

/* Merge a block being freed with the next block if that is free. */
static inline void tlsf_merge_next(tlsf_t* h, unsigned char* b)
{
    unsigned char* n = tlsf_next(b);
    if ((tlsf_size(n) != 0ul) && (tlsf_is_free(n) != 0ul)) {
        tlsf_remove(h, n);
        tlsf_absorb(b, n);
    }
}

static inline void tlsf_free(tlsf_t* h, void* p)
{
    if (p != NULL) {
        unsigned char* b = (unsigned char*)p - TLSF_HDR;
        tlsf_mark_free(b);
        b = tlsf_merge_prev(h, b);
        tlsf_merge_next(h, b);
        tlsf_insert(h, b);
    }
}

/* Usable bytes of a block returned by tlsf_alloc. */
static inline size_t tlsf_block_size(void* p)
{
    return tlsf_size((unsigned char*)p - TLSF_HDR);
}

/* src may be NULL (never grow); grow_bytes 0 means 1 GiB. */
static inline void tlsf_init(tlsf_t* h, tlsf_source_fn src, void* ctx, size_t grow_bytes)
{
    h->fl_bitmap = 0u;
    for (uint32_t i = 0u; i < TLSF_FL_COUNT; i++) {
        h->sl_bitmap[i] = 0u;
    }
    for (uint32_t i = 0u; i < TLSF_CLASSES; i++) {
        h->heads[i] = NULL;
    }
    h->src = src;
    h->src_ctx = ctx;
    h->grow_bytes = (grow_bytes == 0ul) ? TLSF_MAX_REGION : grow_bytes;
}

/* ------------------------------------------------------------------------
 * The heap as a chunk source
 * ------------------------------------------------------------------------ */

static inline void* tlsf_chunk_alloc_(void* ctx, size_t bytes, size_t align)
{
    void* r = tlsf_alloc((tlsf_t*)ctx, bytes, align);
    return r;
}

static inline void tlsf_chunk_free_(void* ctx, void* p)
{
    tlsf_free((tlsf_t*)ctx, p);
}

/* ------------------------------------------------------------------------
 * Pool: rows of row_size bytes in chunks of rows rows, from a chunk source.
 * A chunk is rows * row_size bytes of rows, then one link word.
 * ------------------------------------------------------------------------ */

static inline size_t pool_chunk_bytes(pool_t* p)
{
    return (p->rows * p->row_size) + 8ul;
}

/* Take a chunk and link it into the chunk list. NULL on failure. */
static inline unsigned char* pool_new_chunk(pool_t* p)
{
    void* m = p->src.alloc(p->src.ctx, pool_chunk_bytes(p), p->row_align);
    unsigned char* c = (unsigned char*)m;
    if (c != NULL) {
        va_stp(c, p->rows * p->row_size, p->chunks);
        p->chunks = c;
        p->nchunks = p->nchunks + 1ul;
    }
    return c;
}

/* row_align a power of two; rows >= 1. row_size is rounded up to a
 * multiple of max(8, row_align). 1 on success, 0 on bad parameters.
 */
static inline uint32_t pool_setup(pool_t* p, size_t row_size, size_t row_align, size_t rows)
{
    uint32_t ok = 0u;
    size_t a = (row_align < 8ul) ? 8ul : row_align;
    p->free_head = NULL;
    p->cur = NULL;
    p->next = 0ul;
    p->chunks = NULL;
    p->nchunks = 0ul;
    p->row_size = 0ul;
    p->row_align = a;
    p->rows = 0ul;
    if ((((((a & (a - 1ul)) == 0ul) && (a <= TLSF_MAX_REQUEST)) && (row_size <= TLSF_MAX_REQUEST)) && (rows != 0ul)) && (rows <= TLSF_MAX_REQUEST)) {
        size_t r = (row_size + (a - 1ul)) & ~(a - 1ul);
        if (r == 0ul) {
            r = a;
        }
        if (r <= (TLSF_MAX_REQUEST / rows)) {
            p->row_size = r;
            p->rows = rows;
            ok = 1u;
        }
    }
    return ok;
}

static inline void* pool_alloc(pool_t* p)
{
    unsigned char* r = NULL;
    if (p->free_head != NULL) {
        r = p->free_head;
        p->free_head = va_ldp(r, 0ul);
    } else if ((p->cur != NULL) && (p->next < p->rows)) {
        r = p->cur + (p->next * p->row_size);
        p->next = p->next + 1ul;
    } else if (p->rows != 0ul) {
        unsigned char* c = pool_new_chunk(p);
        if (c != NULL) {
            p->cur = c;
            p->next = 1ul;
            r = c;
        }
    }
    return r;
}

static inline void pool_free(pool_t* p, void* row)
{
    if (row != NULL) {
        va_stp((unsigned char*)row, 0ul, p->free_head);
        p->free_head = (unsigned char*)row;
    }
}

/* Rows the pool can hand out without the source, counting at most k
 * free rows: the rest of the current chunk plus the free list.
 */
static inline size_t pool_avail_upto(pool_t* p, size_t k)
{
    size_t a = (p->cur != NULL) ? (p->rows - p->next) : 0ul;
    unsigned char* q = p->free_head;
    for (size_t i = 0ul; i < k; i++) {
        if (q != NULL) {
            a = a + 1ul;
            q = va_ldp(q, 0ul);
        }
    }
    return a;
}

/* Rows the pool can hand out without the source (walks the free list). */
static inline size_t pool_avail(pool_t* p)
{
    size_t a = pool_avail_upto(p, p->nchunks * p->rows);
    return a;
}

/* Make at least k rows available without the source. 1, or 0 if the
 * source failed (chunks taken before the failure are kept).
 */
static inline uint32_t pool_reserve(pool_t* p, size_t k)
{
    uint32_t ok = 1u;
    size_t a = pool_avail_upto(p, k);
    if (k > a) {
        if (p->rows == 0ul) {
            ok = 0u;
        } else {
            size_t m = ((k - a) + (p->rows - 1ul)) / p->rows;
            for (size_t i = 0ul; i < m; i++) {
                if (ok != 0u) {
                    unsigned char* c = pool_new_chunk(p);
                    if (c == NULL) {
                        ok = 0u;
                    } else {
                        for (size_t j = 0ul; j < p->rows; j++) {
                            unsigned char* r = c + (((p->rows - 1ul) - j) * p->row_size);
                            va_stp(r, 0ul, p->free_head);
                            p->free_head = r;
                        }
                    }
                }
            }
        }
    }
    return ok;
}

/* Return every chunk to the source; the pool is empty afterwards. */
static inline void pool_destroy(pool_t* p)
{
    size_t n = p->nchunks;
    for (size_t i = 0ul; i < n; i++) {
        unsigned char* c = p->chunks;
        p->chunks = va_ldp(c, p->rows * p->row_size);
        p->src.free(p->src.ctx, c);
    }
    p->free_head = NULL;
    p->cur = NULL;
    p->next = 0ul;
    p->chunks = NULL;
    p->nchunks = 0ul;
}

/* END GENERATED */

/* ------------------------------------------------------------------------
 * Wrappers outside the generated code (docs/TRUSTED.md)
 * ------------------------------------------------------------------------ */

static inline chunk_source tlsf_chunk_source(tlsf_t* h)
{
    chunk_source s;
    s.alloc = tlsf_chunk_alloc_;
    s.free = tlsf_chunk_free_;
    s.ctx = h;
    return s;
}

/* row_align a power of two; rows >= 1. row_size is rounded up to a
 * multiple of max(8, row_align). 1 on success, 0 on bad parameters. */
static inline uint32_t pool_init(pool_t* p, chunk_source src, size_t row_size, size_t row_align,
                                 size_t rows)
{
    p->src = src;
    return pool_setup(p, row_size, row_align, rows);
}

/* ------------------------------------------------------------------------
 * Typed layer (outside the proof; docs/TRUSTED.md)
 * ------------------------------------------------------------------------ */

#define tlsf_new(h, T) ((T*)tlsf_alloc((h), sizeof(T), VA_ALIGNOF(T)))

#define POOL_DEFINE(T)                                                                     \
    typedef struct T##_pool {                                                              \
        pool_t p;                                                                          \
    } T##_pool;                                                                            \
    static inline uint32_t T##_pool_init(T##_pool* q, chunk_source src, size_t rows)       \
    {                                                                                      \
        return pool_init(&q->p, src, sizeof(T), VA_ALIGNOF(T), rows);                        \
    }                                                                                      \
    static inline T* T##_pool_alloc(T##_pool* q) { return (T*)pool_alloc(&q->p); }        \
    static inline void T##_pool_free(T##_pool* q, T* x) { pool_free(&q->p, (void*)x); }    \
    static inline uint32_t T##_pool_reserve(T##_pool* q, size_t k)                         \
    {                                                                                      \
        return pool_reserve(&q->p, k);                                                     \
    }                                                                                      \
    static inline void T##_pool_destroy(T##_pool* q) { pool_destroy(&q->p); }

#endif /* VALLOC_ALLOC_H */
