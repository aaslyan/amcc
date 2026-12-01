// TLSF (Two-Level Segregated Fit) Allocator
// A high-performance memory allocator with O(1) allocation and deallocation
//
// Based on the reference TLSF implementation by Matthew Conte.
// This is a header-only C++17 library.

#pragma once

#include "debug.hpp"

#include <algorithm>
#include <climits>
#include <cstddef>
#include <cstdint>
#include <new>
#include <stdexcept>

// Stats tracking: enabled by default, define TLSF_NO_STATS to disable for max perf
#ifndef TLSF_NO_STATS
#define TLSF_STATS_ENABLED 1
#else
#define TLSF_STATS_ENABLED 0
#endif

namespace tlsf {

// Statistics tracking structure
struct AllocatorStats {
    std::size_t total_allocated = 0;
    std::size_t total_free = 0;
    std::size_t allocation_count = 0;
    std::size_t deallocation_count = 0;
    std::size_t peak_usage = 0;
    std::size_t current_usage = 0;
    std::size_t failed_allocations = 0;

    void record_allocation(std::size_t size)
    {
        total_allocated += size;
        allocation_count++;
        current_usage += size;
        peak_usage = std::max(peak_usage, current_usage);
    }

    void record_deallocation(std::size_t size)
    {
        total_free += size;
        deallocation_count++;
        current_usage = (current_usage >= size) ? current_usage - size : 0;
    }

    void record_failed_allocation() { failed_allocations++; }

    double fragmentation_ratio() const
    {
        double result = 0.0;
        if (total_allocated > 0) {
            result = static_cast<double>(current_usage) / total_allocated;
        }
        return result;
    }

    double success_rate() const
    {
        double result = 1.0;
        std::size_t total_attempts = allocation_count + failed_allocations;
        if (total_attempts > 0) {
            result = static_cast<double>(allocation_count) / total_attempts;
        }
        return result;
    }
};

// TLSF (Two-Level Segregated Fit) allocator
class alignas(64) Allocator {
public:
    Allocator(void* pool, std::size_t pool_size)
        : fl_bitmap(0)
        , pool_(static_cast<char*>(pool))
        , pool_size_(pool_size)
    {
        if (!pool || pool_size < sizeof(block_header_t) + block_size_min + block_header_overhead) {
            throw std::invalid_argument("Invalid pool or size");
        }

        for (int i = 0; i < FL_INDEX_COUNT; ++i) {
            sl_bitmap[i] = 0;
            for (int j = 0; j < SL_INDEX_COUNT; ++j) {
                blocks[i][j] = nullptr;
            }
        }

        block_header_t* block = reinterpret_cast<block_header_t*>(pool_);
        const std::size_t size = pool_size_ - block_header_overhead - block_header_overhead;

        block_set_size(block, size);
        block_set_free(block);
        block_set_prev_used(block);
        block->prev_phys_block = nullptr;

        block_header_t* next = block_next(block);
        block_set_size(next, 0);
        block_set_used(next);
        block_set_prev_free(next);
        next->prev_phys_block = block;

        block_insert(block);
    }

    void* allocate(std::size_t size, std::size_t alignment = sizeof(void*))
    {
        const std::size_t adjust = adjust_request_size(size, alignment);
        block_header_t* block = block_locate_free(adjust);
        void* result = block_prepare_used(block, adjust);

        if (result) {
#if TLSF_STATS_ENABLED
            stats_.record_allocation(adjust);
#endif
        } else {
#if TLSF_STATS_ENABLED
            stats_.record_failed_allocation();
#endif
            throw std::bad_alloc();
        }
        return result;
    }

    void deallocate(void* ptr, std::size_t = 0, std::size_t = 0)
    {
        if (ptr) {
            block_header_t* block = block_from_ptr(ptr);
            TLSF_ASSERT(is_valid_block(block), "Invalid block in deallocate");
#if TLSF_STATS_ENABLED
            std::size_t block_size_val = block_size(block);
#endif
            block_mark_as_free(block);
            block = block_merge_prev(block);
            block = block_merge_next(block);
            block_insert(block);
#if TLSF_STATS_ENABLED
            stats_.record_deallocation(block_size_val);
#endif
        }
    }

    const AllocatorStats& get_stats() const { return stats_; }
    void reset_stats() { stats_ = AllocatorStats{}; }
    double get_utilization() const
    {
        double result = 0.0;
#if TLSF_STATS_ENABLED
        if (pool_size_ > 0) {
            result = static_cast<double>(stats_.current_usage) / pool_size_ * 100.0;
        }
#endif
        return result;
    }
    std::size_t pool_size() const { return pool_size_; }

    ~Allocator() = default;
    Allocator(const Allocator&) = delete;
    Allocator& operator=(const Allocator&) = delete;

    Allocator(Allocator&& other) noexcept
        : fl_bitmap(other.fl_bitmap), pool_(other.pool_), pool_size_(other.pool_size_), stats_(std::move(other.stats_))
    {
        std::copy(std::begin(other.sl_bitmap), std::end(other.sl_bitmap), sl_bitmap);
        for (int i = 0; i < FL_INDEX_COUNT; ++i)
            for (int j = 0; j < SL_INDEX_COUNT; ++j)
                blocks[i][j] = other.blocks[i][j];
        other.pool_ = nullptr;
        other.pool_size_ = 0;
    }

    Allocator& operator=(Allocator&& other) noexcept
    {
        if (this != &other) {
            pool_ = other.pool_;
            pool_size_ = other.pool_size_;
            fl_bitmap = other.fl_bitmap;
            stats_ = std::move(other.stats_);
            std::copy(std::begin(other.sl_bitmap), std::end(other.sl_bitmap), sl_bitmap);
            for (int i = 0; i < FL_INDEX_COUNT; ++i)
                for (int j = 0; j < SL_INDEX_COUNT; ++j)
                    blocks[i][j] = other.blocks[i][j];
            other.pool_ = nullptr;
            other.pool_size_ = 0;
        }
        return *this;
    }

private:
    enum {
        SL_INDEX_COUNT_LOG2 = 5,
        ALIGN_SIZE_LOG2 = 2,
        ALIGN_SIZE = (1 << ALIGN_SIZE_LOG2),
        FL_INDEX_MAX = 30,
        SL_INDEX_COUNT = (1 << SL_INDEX_COUNT_LOG2),
        FL_INDEX_SHIFT = (SL_INDEX_COUNT_LOG2 + ALIGN_SIZE_LOG2),
        FL_INDEX_COUNT = (FL_INDEX_MAX - FL_INDEX_SHIFT + 1),
        SMALL_BLOCK_SIZE = 1 << FL_INDEX_SHIFT,
        block_header_free_bit = 1 << 0,
        block_header_prev_free_bit = 1 << 1,
        block_header_overhead = sizeof(void*) + sizeof(std::size_t),
        block_size_min = 16
    };

    struct block_header_t {
        block_header_t* prev_phys_block;
        std::size_t size;
        block_header_t* next_free;
        block_header_t* prev_free;
    };

    // Hot fields first: accessed on every alloc/free in search_suitable_block
    unsigned int fl_bitmap;
    unsigned int sl_bitmap[FL_INDEX_COUNT];
    block_header_t* blocks[FL_INDEX_COUNT][SL_INDEX_COUNT];
    // Cold fields: pool bounds (debug-only validation) and stats
    char* pool_;
    std::size_t pool_size_;
    AllocatorStats stats_;

    static int tlsf_ffs(unsigned int word)
    {
#if defined(__GNUC__)
        return __builtin_ffs(word) - 1;
#else
        int bit = 0;
        if ((word & 0xffff) == 0) { word >>= 16; bit += 16; }
        if ((word & 0xff) == 0) { word >>= 8; bit += 8; }
        if ((word & 0xf) == 0) { word >>= 4; bit += 4; }
        if ((word & 0x3) == 0) { word >>= 2; bit += 2; }
        if ((word & 0x1) == 0) { bit += 1; }
        return bit;
#endif
    }

    static int tlsf_fls(unsigned int word)
    {
#if defined(__GNUC__)
        return word ? 31 - __builtin_clz(word) : -1;
#else
        int bit = 31;
        if (!word) bit -= 1;
        if (!(word & 0xffff0000)) { word <<= 16; bit -= 16; }
        if (!(word & 0xff000000)) { word <<= 8; bit -= 8; }
        if (!(word & 0xf0000000)) { word <<= 4; bit -= 4; }
        if (!(word & 0xc0000000)) { word <<= 2; bit -= 2; }
        if (!(word & 0x80000000)) { bit -= 1; }
        return bit;
#endif
    }

    static std::size_t block_size(const block_header_t* b) { return b->size & ~(block_header_free_bit | block_header_prev_free_bit); }
    static void block_set_size(block_header_t* b, std::size_t s) { b->size = s | (b->size & (block_header_free_bit | block_header_prev_free_bit)); }
    static int block_is_last(const block_header_t* b) { return block_size(b) == 0; }
    static int block_is_free(const block_header_t* b) { return (b->size & block_header_free_bit) != 0; }
    static int block_is_used(const block_header_t* b) { return !block_is_free(b); }
    static int block_is_prev_free(const block_header_t* b) { return (b->size & block_header_prev_free_bit) != 0; }
    static void block_set_free(block_header_t* b) { b->size |= block_header_free_bit; }
    static void block_set_used(block_header_t* b) { b->size &= ~block_header_free_bit; }
    static void block_set_prev_free(block_header_t* b) { b->size |= block_header_prev_free_bit; }
    static void block_set_prev_used(block_header_t* b) { b->size &= ~block_header_prev_free_bit; }
    static block_header_t* block_from_ptr(const void* p) { return reinterpret_cast<block_header_t*>(static_cast<char*>(const_cast<void*>(p)) - block_header_overhead); }
    static void* block_to_ptr(const block_header_t* b) { return reinterpret_cast<char*>(const_cast<block_header_t*>(b)) + block_header_overhead; }
    static block_header_t* block_prev(const block_header_t* b) { return b->prev_phys_block; }
    static block_header_t* block_next(const block_header_t* b) { return reinterpret_cast<block_header_t*>(reinterpret_cast<char*>(const_cast<block_header_t*>(b)) + block_header_overhead + block_size(b)); }

    bool is_valid_block(const block_header_t* b) const
    {
        bool result = false;
        if (b) {
            char* bp = reinterpret_cast<char*>(const_cast<block_header_t*>(b));
            if (bp >= pool_ && bp < pool_ + pool_size_ && bp + block_header_overhead <= pool_ + pool_size_) {
                if (block_is_last(b)) {
                    result = true;
                } else {
                    std::size_t s = block_size(b);
                    if (s >= block_size_min && bp + block_header_overhead + s <= pool_ + pool_size_) {
                        result = true;
                    }
                }
            }
        }
        return result;
    }

    void block_mark_as_free(block_header_t* b)
    {
        block_header_t* n = block_next(b);
        if (!block_is_last(n)) block_set_prev_free(n);
        block_set_free(b);
    }

    void block_mark_as_used(block_header_t* b)
    {
        block_header_t* n = block_next(b);
        if (!block_is_last(n)) block_set_prev_used(n);
        block_set_used(b);
    }

    static void mapping_insert(std::size_t size, int* fli, int* sli)
    {
        int fl, sl;
        if (size < SMALL_BLOCK_SIZE) {
            fl = 0;
            sl = static_cast<int>(size) / (SMALL_BLOCK_SIZE / SL_INDEX_COUNT);
        } else {
            fl = tlsf_fls(size);
            sl = static_cast<int>(size >> (fl - SL_INDEX_COUNT_LOG2)) ^ (1 << SL_INDEX_COUNT_LOG2);
            fl -= (FL_INDEX_SHIFT - 1);
        }
        *fli = fl; *sli = sl;
    }

    static void mapping_search(std::size_t size, int* fli, int* sli)
    {
        if (size >= SMALL_BLOCK_SIZE) size += (1 << (tlsf_fls(size) - SL_INDEX_COUNT_LOG2)) - 1;
        mapping_insert(size, fli, sli);
    }

    void remove_free_block(block_header_t* b, int fl, int sl)
    {
        block_header_t* p = b->prev_free;
        block_header_t* n = b->next_free;
        if (n) n->prev_free = p;
        if (p) p->next_free = n;
        if (blocks[fl][sl] == b) {
            blocks[fl][sl] = n;
            if (!n) {
                sl_bitmap[fl] &= ~(1U << sl);
                if (!sl_bitmap[fl]) fl_bitmap &= ~(1U << fl);
            }
        }
    }

    void insert_free_block(block_header_t* b, int fl, int sl)
    {
        block_header_t* c = blocks[fl][sl];
        b->next_free = c;
        b->prev_free = nullptr;
        if (c) c->prev_free = b;
        blocks[fl][sl] = b;
        fl_bitmap |= (1U << fl);
        sl_bitmap[fl] |= (1U << sl);
    }

    void block_remove(block_header_t* b) { int fl, sl; mapping_insert(block_size(b), &fl, &sl); remove_free_block(b, fl, sl); }
    void block_insert(block_header_t* b) { int fl, sl; mapping_insert(block_size(b), &fl, &sl); insert_free_block(b, fl, sl); }
    int block_can_split(block_header_t* b, std::size_t s) { return block_size(b) >= s + block_header_overhead + block_size_min; }

    block_header_t* block_split(block_header_t* b, std::size_t s)
    {
        block_header_t* r = reinterpret_cast<block_header_t*>(reinterpret_cast<char*>(b) + block_header_overhead + s);
        block_set_size(r, block_size(b) - (s + block_header_overhead));
        r->prev_phys_block = b;
        block_set_size(b, s);
        block_header_t* n = block_next(r);
        n->prev_phys_block = r;
        return r;
    }

    block_header_t* block_absorb(block_header_t* p, block_header_t* b)
    {
        p->size = (block_size(p) + block_size(b) + block_header_overhead) | (p->size & (block_header_free_bit | block_header_prev_free_bit));
        block_header_t* n = block_next(p);
        n->prev_phys_block = p;
        return p;
    }

    block_header_t* block_merge_prev(block_header_t* b)
    {
        if (block_is_prev_free(b)) {
            block_header_t* p = block_prev(b);
            if (p) { block_remove(p); b = block_absorb(p, b); }
        }
        return b;
    }

    block_header_t* block_merge_next(block_header_t* b)
    {
        block_header_t* n = block_next(b);
        if (!block_is_last(n) && block_is_free(n)) { block_remove(n); b = block_absorb(b, n); }
        return b;
    }

    void block_trim_free(block_header_t* b, std::size_t s)
    {
        if (block_can_split(b, s)) {
            block_header_t* r = block_split(b, s);
            block_set_free(r);
            block_set_prev_used(r);
            block_insert(r);
        }
    }

    block_header_t* block_locate_free(std::size_t s)
    {
        int fl = 0, sl = 0;
        block_header_t* b = nullptr;
        if (s) {
            mapping_search(s, &fl, &sl);
            if (fl < FL_INDEX_COUNT) b = search_suitable_block(&fl, &sl);
        }
        if (b) remove_free_block(b, fl, sl);
        return b;
    }

    void* block_prepare_used(block_header_t* b, std::size_t s)
    {
        void* result = nullptr;
        if (b) {
            block_trim_free(b, s);
            block_mark_as_used(b);
            result = block_to_ptr(b);
        }
        return result;
    }

    block_header_t* search_suitable_block(int* fli, int* sli)
    {
        block_header_t* result = nullptr;
        int fl = *fli, sl = *sli;
        unsigned int sl_map = sl_bitmap[fl] & (~0U << sl);
        if (!sl_map) {
            unsigned int fl_map = fl_bitmap & (~0U << (fl + 1));
            if (fl_map) {
                fl = tlsf_ffs(fl_map);
                *fli = fl;
                sl_map = sl_bitmap[fl];
            }
        }
        if (sl_map) {
            sl = tlsf_ffs(sl_map);
            *sli = sl;
            result = blocks[fl][sl];
        }
        return result;
    }

    static std::size_t adjust_request_size(std::size_t s, std::size_t a)
    {
        std::size_t result = 0;
        if (s) {
            std::size_t aligned = (s + a - 1) & ~(a - 1);
            result = aligned < block_size_min ? block_size_min : aligned;
        }
        return result;
    }
};

} // namespace tlsf
