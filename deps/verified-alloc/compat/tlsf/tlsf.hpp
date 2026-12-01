// TLSF Allocator Library - C++ wrapper over alloc.h
// Same names, namespace, signatures, exceptions and stats types as
// reference/tlsf-allocator/include/tlsf/tlsf.hpp; the allocator itself is
// the C heap in alloc.h (docs/DESIGN.md section 8).

#pragma once

#include "debug.hpp"
#include "../../alloc.h"

#include <algorithm>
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
            result = static_cast<double>(current_usage) / static_cast<double>(total_allocated);
        }
        return result;
    }

    double success_rate() const
    {
        double result = 1.0;
        std::size_t total_attempts = allocation_count + failed_allocations;
        if (total_attempts > 0) {
            result = static_cast<double>(allocation_count) / static_cast<double>(total_attempts);
        }
        return result;
    }
};

// TLSF (Two-Level Segregated Fit) allocator over a caller-supplied pool.
// The pool never grows (no region source), as in the basis.
class alignas(64) Allocator {
public:
    Allocator(void* pool, std::size_t pool_size)
        : m_heap()
        , m_pool_size(pool_size)
    {
        // Same threshold as the basis: header (32) + minimum block + overhead.
        if (!pool || pool_size < kMinPool) {
            throw std::invalid_argument("Invalid pool or size");
        }
        tlsf_init(&m_heap, nullptr, nullptr, 0);
        if (tlsf_add_region(&m_heap, pool, pool_size) == 0u) {
            throw std::invalid_argument("Invalid pool or size");
        }
    }

    void* allocate(std::size_t size, std::size_t alignment = sizeof(void*))
    {
        void* result = tlsf_alloc(&m_heap, size, alignment);

        if (result) {
#if TLSF_STATS_ENABLED
            m_stats.record_allocation(tlsf_block_size(result));
#endif
        } else {
#if TLSF_STATS_ENABLED
            m_stats.record_failed_allocation();
#endif
            throw std::bad_alloc();
        }
        return result;
    }

    void deallocate(void* ptr, std::size_t = 0, std::size_t = 0)
    {
        if (ptr) {
#if TLSF_STATS_ENABLED
            std::size_t block_size_val = tlsf_block_size(ptr);
#endif
            tlsf_free(&m_heap, ptr);
#if TLSF_STATS_ENABLED
            m_stats.record_deallocation(block_size_val);
#endif
        }
    }

    const AllocatorStats& get_stats() const { return m_stats; }
    void reset_stats() { m_stats = AllocatorStats{}; }
    double get_utilization() const
    {
        double result = 0.0;
#if TLSF_STATS_ENABLED
        if (m_pool_size > 0) {
            result = static_cast<double>(m_stats.current_usage) / static_cast<double>(m_pool_size) * 100.0;
        }
#endif
        return result;
    }
    std::size_t pool_size() const { return m_pool_size; }

    ~Allocator() = default;
    Allocator(const Allocator&) = delete;
    Allocator& operator=(const Allocator&) = delete;

    // Moving copies the control structure: nothing in the pool points at it.
    Allocator(Allocator&& other) noexcept
        : m_heap(other.m_heap)
        , m_pool_size(other.m_pool_size)
        , m_stats(std::move(other.m_stats))
    {
        tlsf_init(&other.m_heap, nullptr, nullptr, 0);
        other.m_pool_size = 0;
    }

    Allocator& operator=(Allocator&& other) noexcept
    {
        if (this != &other) {
            m_heap = other.m_heap;
            m_pool_size = other.m_pool_size;
            m_stats = std::move(other.m_stats);
            tlsf_init(&other.m_heap, nullptr, nullptr, 0);
            other.m_pool_size = 0;
        }
        return *this;
    }

private:
    // sizeof(block_header_t) + block_size_min + block_header_overhead in the basis
    static constexpr std::size_t kMinPool = 4 * sizeof(void*) + 16 + 2 * sizeof(void*);

    tlsf_t m_heap;
    std::size_t m_pool_size;
    AllocatorStats m_stats;
};

} // namespace tlsf
