// Extensive TLSF Allocator Tests
// Tests edge cases, stress scenarios, and correctness

#include "test_common.hpp"
#include <tlsf/allocator.hpp>
#include <algorithm>
#include <cstring>
#include <memory>
#include <random>
#include <vector>
#include <set>
#include <chrono>

// ============================================================================
// Basic Functionality Tests
// ============================================================================

void test_basic_alloc_dealloc()
{
    TEST("Basic allocation and deallocation");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* ptr = alloc.allocate(128);
    ASSERT(ptr != nullptr, "allocation returned null");

    // Write to memory to ensure it's usable
    memset(ptr, 0xAB, 128);

    alloc.deallocate(ptr);
    PASS();
}

void test_zero_size_allocation()
{
    TEST("Zero size allocation handling");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    // Zero size may throw or return minimum block - both are valid
    try {
        void* ptr = alloc.allocate(0);
        if (ptr) alloc.deallocate(ptr);
    } catch (const std::bad_alloc&) {
        // Expected behavior for zero size
    }
    PASS();
}

void test_null_deallocation()
{
    TEST("Null pointer deallocation");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    // Should not crash
    alloc.deallocate(nullptr);
    PASS();
}

void test_minimum_allocation()
{
    TEST("Minimum size allocation");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* ptr = alloc.allocate(1);
    ASSERT(ptr != nullptr, "minimum allocation failed");

    // Should be able to write at least 1 byte
    *(char*)ptr = 'X';

    alloc.deallocate(ptr);
    PASS();
}

void test_large_allocation()
{
    TEST("Large allocation (near pool size)");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    // Try to allocate a large portion of the pool (accounting for overhead)
    // TLSF needs space for block headers, so we can't allocate the full size
    void* ptr = alloc.allocate(POOL_SIZE / 2);
    ASSERT(ptr != nullptr, "large allocation failed");

    alloc.deallocate(ptr);
    PASS();
}

// ============================================================================
// Alignment Tests
// ============================================================================

void test_default_alignment()
{
    TEST("Default alignment (sizeof(void*))");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    for (int i = 0; i < 100; ++i) {
        void* ptr = alloc.allocate(64 + i);
        ASSERT(reinterpret_cast<uintptr_t>(ptr) % sizeof(void*) == 0,
               "not aligned to sizeof(void*)");
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_various_alignments()
{
    TEST("Various alignment requests (4, 8, 16 bytes)");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    size_t alignments[] = {4, 8, 16};
    for (size_t align : alignments) {
        void* ptr = alloc.allocate(128, align);
        ASSERT(ptr != nullptr, "allocation failed");
        ASSERT(reinterpret_cast<uintptr_t>(ptr) % align == 0, "alignment mismatch");
        alloc.deallocate(ptr);
    }
    PASS();
}

// ============================================================================
// Memory Pattern Tests
// ============================================================================

void test_sequential_allocations()
{
    TEST("Sequential allocations (1000 blocks)");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    for (int i = 0; i < 1000; ++i) {
        void* ptr = alloc.allocate(1024);
        ASSERT(ptr != nullptr, "allocation failed");
        memset(ptr, i & 0xFF, 1024);
        ptrs.push_back(ptr);
    }

    // Verify memory contents
    for (int i = 0; i < 1000; ++i) {
        unsigned char expected = i & 0xFF;
        unsigned char* data = static_cast<unsigned char*>(ptrs[i]);
        ASSERT(data[0] == expected && data[1023] == expected, "memory corrupted");
    }

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_reverse_deallocation()
{
    TEST("Reverse order deallocation (LIFO)");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    for (int i = 0; i < 500; ++i) {
        void* ptr = alloc.allocate(2048);
        ASSERT(ptr != nullptr, "allocation failed");
        ptrs.push_back(ptr);
    }

    // Free in reverse order
    for (int i = 499; i >= 0; --i) {
        alloc.deallocate(ptrs[i]);
    }

    // Should be able to allocate large block after all freed
    void* large = alloc.allocate(POOL_SIZE / 2);
    ASSERT(large != nullptr, "post-free allocation failed");
    alloc.deallocate(large);
    PASS();
}

void test_random_deallocation()
{
    TEST("Random order deallocation");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    for (int i = 0; i < 500; ++i) {
        void* ptr = alloc.allocate(1024 + (i % 100) * 64);
        ASSERT(ptr != nullptr, "allocation failed");
        ptrs.push_back(ptr);
    }

    // Shuffle and free
    std::mt19937 rng(42);
    std::shuffle(ptrs.begin(), ptrs.end(), rng);

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_interleaved_alloc_free()
{
    TEST("Interleaved alloc/free pattern");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    std::mt19937 rng(123);

    for (int i = 0; i < 10000; ++i) {
        if (ptrs.empty() || (rng() % 2 == 0 && ptrs.size() < 1000)) {
            size_t size = 16 + (rng() % 4096);
            void* ptr = alloc.allocate(size);
            if (ptr) ptrs.push_back(ptr);
        } else {
            size_t idx = rng() % ptrs.size();
            alloc.deallocate(ptrs[idx]);
            ptrs.erase(ptrs.begin() + idx);
        }
    }

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

// ============================================================================
// Block Merging Tests
// ============================================================================

void test_forward_coalescing()
{
    TEST("Forward block coalescing");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* p1 = alloc.allocate(1024);
    void* p2 = alloc.allocate(1024);
    void* p3 = alloc.allocate(1024);

    // Free in order - should coalesce
    alloc.deallocate(p1);
    alloc.deallocate(p2);
    alloc.deallocate(p3);

    // Should be able to allocate combined size
    void* large = alloc.allocate(2500);
    ASSERT(large != nullptr, "coalescing failed");
    alloc.deallocate(large);
    PASS();
}

void test_backward_coalescing()
{
    TEST("Backward block coalescing");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* p1 = alloc.allocate(1024);
    void* p2 = alloc.allocate(1024);
    void* p3 = alloc.allocate(1024);

    // Free in reverse - should coalesce
    alloc.deallocate(p3);
    alloc.deallocate(p2);
    alloc.deallocate(p1);

    void* large = alloc.allocate(2500);
    ASSERT(large != nullptr, "coalescing failed");
    alloc.deallocate(large);
    PASS();
}

void test_middle_coalescing()
{
    TEST("Middle block coalescing");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* p1 = alloc.allocate(1024);
    void* p2 = alloc.allocate(1024);
    void* p3 = alloc.allocate(1024);
    void* p4 = alloc.allocate(1024);
    void* p5 = alloc.allocate(1024);

    // Free outer blocks first, then middle
    alloc.deallocate(p1);
    alloc.deallocate(p3);
    alloc.deallocate(p5);
    alloc.deallocate(p2); // Should coalesce with p1 and p3
    alloc.deallocate(p4); // Should coalesce with p3 and p5

    void* large = alloc.allocate(4000);
    ASSERT(large != nullptr, "coalescing failed");
    alloc.deallocate(large);
    PASS();
}

// ============================================================================
// Statistics Tests
// ============================================================================

void test_allocation_counting()
{
    TEST("Allocation count tracking");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    for (int i = 0; i < 100; ++i) {
        ptrs.push_back(alloc.allocate(128));
    }

    const auto& stats = alloc.get_stats();
    ASSERT(stats.allocation_count == 100, "wrong allocation count");

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }

    ASSERT(stats.deallocation_count == 100, "wrong deallocation count");
    PASS();
}

void test_peak_usage_tracking()
{
    TEST("Peak usage tracking");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    void* p1 = alloc.allocate(10000);
    void* p2 = alloc.allocate(20000);
    size_t peak_after_alloc = alloc.get_stats().peak_usage;

    alloc.deallocate(p1);
    alloc.deallocate(p2);

    // Peak should remain the same after deallocation
    ASSERT(alloc.get_stats().peak_usage == peak_after_alloc, "peak changed after free");
    ASSERT(alloc.get_stats().current_usage == 0, "current usage not zero");
    PASS();
}

void test_utilization_calculation()
{
    TEST("Utilization percentage calculation");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    ASSERT(alloc.get_utilization() == 0.0, "initial utilization not zero");

    void* ptr = alloc.allocate(POOL_SIZE / 2);
    double util = alloc.get_utilization();
    ASSERT(util > 40.0 && util < 60.0, "utilization out of expected range");

    alloc.deallocate(ptr);
    ASSERT(alloc.get_utilization() == 0.0, "final utilization not zero");
    PASS();
}

// ============================================================================
// Stress Tests
// ============================================================================

void test_rapid_small_allocations()
{
    TEST("Rapid small allocations (10000 x 64 bytes)");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    ptrs.reserve(10000);

    for (int i = 0; i < 10000; ++i) {
        void* ptr = alloc.allocate(64);
        ASSERT(ptr != nullptr, "allocation failed");
        ptrs.push_back(ptr);
    }

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_mixed_size_allocations()
{
    TEST("Mixed size allocations (16B to 64KB)");

    constexpr size_t POOL_SIZE = 256 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::mt19937 rng(999);
    std::vector<std::pair<void*, size_t>> ptrs;

    size_t sizes[] = {16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536};

    for (int i = 0; i < 5000; ++i) {
        size_t size = sizes[rng() % 13];
        void* ptr = alloc.allocate(size);
        ASSERT(ptr != nullptr, "allocation failed");
        memset(ptr, 0xCD, size);
        ptrs.push_back({ptr, size});
    }

    // Verify memory
    for (auto& [ptr, size] : ptrs) {
        unsigned char* data = static_cast<unsigned char*>(ptr);
        ASSERT(data[0] == 0xCD && data[size-1] == 0xCD, "memory corrupted");
    }

    for (auto& [ptr, size] : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_fragmentation_resistance()
{
    TEST("Fragmentation resistance (checkerboard pattern)");

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;

    // Allocate 1000 blocks
    for (int i = 0; i < 1000; ++i) {
        void* ptr = alloc.allocate(1024);
        ASSERT(ptr != nullptr, "initial allocation failed");
        ptrs.push_back(ptr);
    }

    // Free every other block (creates holes)
    for (int i = 0; i < 1000; i += 2) {
        alloc.deallocate(ptrs[i]);
        ptrs[i] = nullptr;
    }

    // Should still be able to allocate from merged free space
    int successful = 0;
    for (int i = 0; i < 100; ++i) {
        void* ptr = alloc.allocate(512);
        if (ptr) {
            successful++;
            alloc.deallocate(ptr);
        }
    }
    ASSERT(successful == 100, "fragmentation caused allocation failures");

    // Cleanup
    for (void* ptr : ptrs) {
        if (ptr) alloc.deallocate(ptr);
    }
    PASS();
}

void test_reallocation_pattern()
{
    TEST("Reallocation pattern (free and reuse)");

    constexpr size_t POOL_SIZE = 32 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    // Simulate realloc pattern
    for (int round = 0; round < 100; ++round) {
        void* ptr = alloc.allocate(1024);
        ASSERT(ptr != nullptr, "allocation failed");
        memset(ptr, round & 0xFF, 1024);

        void* new_ptr = alloc.allocate(2048);
        ASSERT(new_ptr != nullptr, "larger allocation failed");
        memcpy(new_ptr, ptr, 1024);
        alloc.deallocate(ptr);

        void* final_ptr = alloc.allocate(4096);
        ASSERT(final_ptr != nullptr, "final allocation failed");
        memcpy(final_ptr, new_ptr, 2048);
        alloc.deallocate(new_ptr);
        alloc.deallocate(final_ptr);
    }
    PASS();
}

// ============================================================================
// Edge Cases
// ============================================================================

void test_exact_fit_allocation()
{
    TEST("Exact fit allocation");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    // Allocate blocks that should fit exactly in size classes
    size_t sizes[] = {16, 32, 64, 128, 256, 512, 1024};
    std::vector<void*> ptrs;

    for (size_t size : sizes) {
        void* ptr = alloc.allocate(size);
        ASSERT(ptr != nullptr, "exact fit allocation failed");
        ptrs.push_back(ptr);
    }

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_pool_exhaustion()
{
    TEST("Pool exhaustion handling");

    constexpr size_t POOL_SIZE = 64 * 1024; // Small pool
    auto pool = std::make_unique<char[]>(POOL_SIZE);
    tlsf::Allocator alloc(pool.get(), POOL_SIZE);

    std::vector<void*> ptrs;
    bool exhausted = false;

    // Keep allocating until exhaustion
    for (int i = 0; i < 1000; ++i) {
        try {
            void* ptr = alloc.allocate(1024);
            ptrs.push_back(ptr);
        } catch (const std::bad_alloc&) {
            exhausted = true;
            break;
        }
    }

    ASSERT(exhausted, "pool should have been exhausted");
    ASSERT(alloc.get_stats().failed_allocations > 0, "no failures recorded");

    for (void* ptr : ptrs) {
        alloc.deallocate(ptr);
    }
    PASS();
}

void test_move_semantics()
{
    TEST("Move semantics correctness");

    constexpr size_t POOL_SIZE = 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    tlsf::Allocator alloc1(pool.get(), POOL_SIZE);
    void* ptr = alloc1.allocate(1024);
    memset(ptr, 0xAB, 1024);

    tlsf::Allocator alloc2 = std::move(alloc1);

    // Verify data intact
    unsigned char* data = static_cast<unsigned char*>(ptr);
    ASSERT(data[0] == 0xAB && data[1023] == 0xAB, "data corrupted after move");

    alloc2.deallocate(ptr);

    // New allocation should work
    void* ptr2 = alloc2.allocate(2048);
    ASSERT(ptr2 != nullptr, "allocation after move failed");
    alloc2.deallocate(ptr2);
    PASS();
}

// ============================================================================
// Main
// ============================================================================

int main()
{
    print_test_banner("TLSF ALLOCATOR EXTENSIVE TEST SUITE");

    printf("-- Basic Functionality ------------------------------------------------\n");
    test_basic_alloc_dealloc();
    test_zero_size_allocation();
    test_null_deallocation();
    test_minimum_allocation();
    test_large_allocation();

    printf("\n-- Alignment ----------------------------------------------------------\n");
    test_default_alignment();
    test_various_alignments();

    printf("\n-- Memory Patterns ----------------------------------------------------\n");
    test_sequential_allocations();
    test_reverse_deallocation();
    test_random_deallocation();
    test_interleaved_alloc_free();

    printf("\n-- Block Merging ------------------------------------------------------\n");
    test_forward_coalescing();
    test_backward_coalescing();
    test_middle_coalescing();

    printf("\n-- Statistics ---------------------------------------------------------\n");
    test_allocation_counting();
    test_peak_usage_tracking();
    test_utilization_calculation();

    printf("\n-- Stress Tests -------------------------------------------------------\n");
    test_rapid_small_allocations();
    test_mixed_size_allocations();
    test_fragmentation_resistance();
    test_reallocation_pattern();

    printf("\n-- Edge Cases ---------------------------------------------------------\n");
    test_exact_fit_allocation();
    test_pool_exhaustion();
    test_move_semantics();

    print_test_results();
    return tests_failed > 0 ? 1 : 0;
}
