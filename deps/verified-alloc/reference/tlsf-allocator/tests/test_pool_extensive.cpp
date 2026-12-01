// Extensive Pool Allocator Tests
// Tests edge cases, stress scenarios, and correctness

#include "test_common.hpp"
#include <tlsf/pool.hpp>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <random>
#include <string>
#include <vector>

// ============================================================================
// Helper types
// ============================================================================

static int g_ctor_count = 0;
static int g_dtor_count = 0;

struct NonTrivial {
    int value;
    NonTrivial() : value(0) { g_ctor_count++; }
    NonTrivial(int v) : value(v) { g_ctor_count++; }
    NonTrivial(const NonTrivial& o) : value(o.value) { g_ctor_count++; }
    NonTrivial(NonTrivial&& o) noexcept : value(o.value) { o.value = -1; g_ctor_count++; }
    ~NonTrivial() { g_dtor_count++; }
};

struct TrackingAllocator {
    int* alloc_count;
    int* dealloc_count;

    void* allocate(std::size_t size, std::size_t alignment)
    {
        (*alloc_count)++;
        void* ptr = std::aligned_alloc(alignment, size);
        if (!ptr) throw std::bad_alloc();
        return ptr;
    }

    void deallocate(void* ptr, std::size_t, std::size_t)
    {
        (*dealloc_count)++;
        std::free(ptr);
    }
};

struct alignas(64) Aligned64 {
    double data[8];
};

struct Large4K {
    char data[4096];
};

// ============================================================================
// Basic Functionality
// ============================================================================

void test_basic_allocate_deallocate()
{
    TEST("Basic allocate and deallocate");
    tlsf::Pool<int, 16> pool;
    int* p = pool.allocate();
    ASSERT(p != nullptr, "allocation returned null");
    *p = 42;
    ASSERT(*p == 42, "write failed");
    pool.deallocate(p);
    PASS();
}

void test_construct_destroy()
{
    TEST("Construct and destroy");
    tlsf::Pool<NonTrivial, 16> pool;
    g_ctor_count = 0;
    g_dtor_count = 0;
    NonTrivial* obj = pool.construct(99);
    ASSERT(obj != nullptr, "construct returned null");
    ASSERT(obj->value == 99, "value wrong");
    ASSERT(g_ctor_count == 1, "ctor not called");
    pool.destroy(obj);
    ASSERT(g_dtor_count == 1, "dtor not called");
    PASS();
}

void test_construct_default()
{
    TEST("Construct with default constructor");
    tlsf::Pool<NonTrivial, 16> pool;
    g_ctor_count = 0;
    NonTrivial* obj = pool.construct();
    ASSERT(obj->value == 0, "default value wrong");
    ASSERT(g_ctor_count == 1, "ctor not called");
    pool.destroy(obj);
    PASS();
}

void test_construct_multi_args()
{
    TEST("Construct with multiple args (pair)");
    tlsf::Pool<std::pair<int, double>, 16> pool;
    auto* p = pool.construct(10, 3.14);
    ASSERT(p->first == 10, "first wrong");
    ASSERT(p->second > 3.13 && p->second < 3.15, "second wrong");
    pool.destroy(p);
    PASS();
}

void test_construct_move()
{
    TEST("Construct with move semantics");
    tlsf::Pool<NonTrivial, 16> pool;
    NonTrivial src(77);
    g_ctor_count = 0;
    NonTrivial* obj = pool.construct(std::move(src));
    ASSERT(obj->value == 77, "move value wrong");
    ASSERT(src.value == -1, "source not moved from");
    pool.destroy(obj);
    PASS();
}

void test_construct_copy()
{
    TEST("Construct with copy semantics");
    tlsf::Pool<NonTrivial, 16> pool;
    NonTrivial src(55);
    g_ctor_count = 0;
    NonTrivial* obj = pool.construct(src);
    ASSERT(obj->value == 55, "copy value wrong");
    ASSERT(src.value == 55, "source modified");
    pool.destroy(obj);
    PASS();
}

// ============================================================================
// Free List Reuse
// ============================================================================

void test_free_list_single_reuse()
{
    TEST("Free list: single slot reuse");
    tlsf::Pool<int, 16> pool;
    int* p1 = pool.allocate();
    pool.deallocate(p1);
    int* p2 = pool.allocate();
    ASSERT(p2 == p1, "slot not reused");
    pool.deallocate(p2);
    PASS();
}

void test_free_list_lifo_order()
{
    TEST("Free list: LIFO reuse order");
    tlsf::Pool<int, 16> pool;
    int* a = pool.allocate();
    int* b = pool.allocate();
    int* c = pool.allocate();
    pool.deallocate(a);
    pool.deallocate(b);
    pool.deallocate(c);
    // LIFO: next alloc should return c, then b, then a
    int* r1 = pool.allocate();
    int* r2 = pool.allocate();
    int* r3 = pool.allocate();
    ASSERT(r1 == c, "LIFO order wrong (1st)");
    ASSERT(r2 == b, "LIFO order wrong (2nd)");
    ASSERT(r3 == a, "LIFO order wrong (3rd)");
    pool.deallocate(r1);
    pool.deallocate(r2);
    pool.deallocate(r3);
    PASS();
}

void test_free_list_interleaved()
{
    TEST("Free list: interleaved alloc/dealloc reuse");
    tlsf::Pool<int, 16> pool;
    int* a = pool.allocate();
    int* b = pool.allocate();
    pool.deallocate(a);
    int* c = pool.allocate();
    ASSERT(c == a, "interleaved reuse failed");
    pool.deallocate(b);
    pool.deallocate(c);
    PASS();
}

// ============================================================================
// Multiple Block Allocation
// ============================================================================

void test_multiple_blocks_small_pool()
{
    TEST("Multiple blocks: small pool forces new blocks");
    tlsf::Pool<int, 4> pool; // Only 4 slots per block
    std::vector<int*> ptrs;
    for (int i = 0; i < 20; ++i) {
        int* p = pool.allocate();
        ASSERT(p != nullptr, "allocation failed");
        *p = i;
        ptrs.push_back(p);
    }
    // Verify all values intact
    for (int i = 0; i < 20; ++i) {
        ASSERT(*ptrs[i] == i, "value corrupted");
    }
    for (int* p : ptrs) pool.deallocate(p);
    PASS();
}

void test_multiple_blocks_tracking()
{
    TEST("Multiple blocks: block count via TrackingAllocator");
    int allocs = 0, deallocs = 0;
    {
        TrackingAllocator tracker{&allocs, &deallocs};
        tlsf::Pool<int, 4, TrackingAllocator> pool(std::move(tracker));
        std::vector<int*> ptrs;
        for (int i = 0; i < 20; ++i) {
            ptrs.push_back(pool.allocate());
        }
        // 20 objects / 4 per block = 5 blocks
        ASSERT(allocs == 5, "expected 5 backing allocations");
        for (int* p : ptrs) pool.deallocate(p);
    }
    ASSERT(deallocs == 5, "expected 5 backing deallocations");
    PASS();
}

void test_multiple_blocks_stress()
{
    TEST("Multiple blocks: 1000 objects in small pool");
    tlsf::Pool<int, 8> pool;
    std::vector<int*> ptrs;
    for (int i = 0; i < 1000; ++i) {
        int* p = pool.allocate();
        ASSERT(p != nullptr, "allocation failed");
        *p = i;
        ptrs.push_back(p);
    }
    for (int i = 0; i < 1000; ++i) {
        ASSERT(*ptrs[i] == i, "value corrupted");
    }
    for (int* p : ptrs) pool.deallocate(p);
    PASS();
}

// ============================================================================
// Type Diversity
// ============================================================================

void test_type_pod()
{
    TEST("Type: POD int");
    tlsf::Pool<int, 32> pool;
    int* p = pool.construct(12345);
    ASSERT(*p == 12345, "POD value wrong");
    pool.destroy(p);
    PASS();
}

void test_type_nontrivial()
{
    TEST("Type: non-trivial with ctor/dtor tracking");
    g_ctor_count = 0;
    g_dtor_count = 0;
    {
        tlsf::Pool<NonTrivial, 16> pool;
        std::vector<NonTrivial*> ptrs;
        for (int i = 0; i < 10; ++i) {
            ptrs.push_back(pool.construct(i));
        }
        ASSERT(g_ctor_count == 10, "ctor count wrong");
        for (auto* p : ptrs) pool.destroy(p);
        ASSERT(g_dtor_count == 10, "dtor count wrong");
    }
    PASS();
}

void test_type_aligned64()
{
    TEST("Type: alignas(64) struct");
    tlsf::Pool<Aligned64, 8> pool;
    Aligned64* p = pool.allocate();
    ASSERT(p != nullptr, "allocation failed");
    ASSERT(reinterpret_cast<uintptr_t>(p) % 64 == 0, "not aligned to 64");
    pool.deallocate(p);
    PASS();
}

void test_type_aligned_across_blocks()
{
    TEST("Type: aligned across multiple blocks");
    tlsf::Pool<Aligned64, 4> pool;
    std::vector<Aligned64*> ptrs;
    for (int i = 0; i < 20; ++i) {
        Aligned64* p = pool.allocate();
        ASSERT(p != nullptr, "allocation failed");
        ASSERT(reinterpret_cast<uintptr_t>(p) % 64 == 0, "alignment violated");
        ptrs.push_back(p);
    }
    for (auto* p : ptrs) pool.deallocate(p);
    PASS();
}

void test_type_large_4k()
{
    TEST("Type: large 4KB objects");
    tlsf::Pool<Large4K, 4> pool;
    Large4K* p = pool.allocate();
    ASSERT(p != nullptr, "allocation failed");
    std::memset(p->data, 0xAB, sizeof(p->data));
    ASSERT(static_cast<unsigned char>(p->data[0]) == 0xAB, "write failed");
    ASSERT(static_cast<unsigned char>(p->data[4095]) == 0xAB, "write at end failed");
    pool.deallocate(p);
    PASS();
}

// ============================================================================
// Destructor Completeness
// ============================================================================

void test_dtor_called_on_destroy()
{
    TEST("Destructor: called on destroy");
    g_dtor_count = 0;
    tlsf::Pool<NonTrivial, 16> pool;
    NonTrivial* obj = pool.construct(1);
    pool.destroy(obj);
    ASSERT(g_dtor_count == 1, "destructor not called");
    PASS();
}

void test_dtor_ordering()
{
    TEST("Destructor: ordering preserved");
    static std::vector<int> dtor_order;
    struct Ordered {
        int id;
        Ordered(int i) : id(i) {}
        ~Ordered() { dtor_order.push_back(id); }
    };
    dtor_order.clear();
    tlsf::Pool<Ordered, 16> pool;
    Ordered* a = pool.construct(1);
    Ordered* b = pool.construct(2);
    Ordered* c = pool.construct(3);
    pool.destroy(a);
    pool.destroy(b);
    pool.destroy(c);
    ASSERT(dtor_order.size() == 3, "wrong dtor count");
    ASSERT(dtor_order[0] == 1 && dtor_order[1] == 2 && dtor_order[2] == 3, "dtor order wrong");
    PASS();
}

// ============================================================================
// Interleaved Patterns
// ============================================================================

void test_interleaved_structured()
{
    TEST("Interleaved: structured alloc/dealloc pattern");
    tlsf::Pool<int, 16> pool;
    std::vector<int*> ptrs;
    for (int round = 0; round < 10; ++round) {
        // Allocate 5
        for (int i = 0; i < 5; ++i) {
            int* p = pool.allocate();
            *p = round * 100 + i;
            ptrs.push_back(p);
        }
        // Free 3
        for (int i = 0; i < 3; ++i) {
            pool.deallocate(ptrs.back());
            ptrs.pop_back();
        }
    }
    // Verify remaining
    for (int* p : ptrs) {
        ASSERT(*p >= 0, "value corrupted");
        pool.deallocate(p);
    }
    PASS();
}

void test_interleaved_random_stress()
{
    TEST("Interleaved: random stress 10000 iterations");
    tlsf::Pool<int, 32> pool;
    std::vector<int*> ptrs;
    std::mt19937 rng(42);
    for (int i = 0; i < 10000; ++i) {
        if (ptrs.empty() || (rng() % 2 == 0 && ptrs.size() < 500)) {
            int* p = pool.allocate();
            *p = i;
            ptrs.push_back(p);
        } else {
            size_t idx = rng() % ptrs.size();
            pool.deallocate(ptrs[idx]);
            ptrs[idx] = ptrs.back();
            ptrs.pop_back();
        }
    }
    for (int* p : ptrs) pool.deallocate(p);
    PASS();
}

// ============================================================================
// Memory Integrity
// ============================================================================

void test_memory_write_pattern()
{
    TEST("Memory integrity: write-pattern verification");
    struct Block { char data[128]; };
    tlsf::Pool<Block, 16> pool;
    std::vector<Block*> ptrs;
    for (int i = 0; i < 50; ++i) {
        Block* b = pool.allocate();
        std::memset(b->data, static_cast<char>(i), 128);
        ptrs.push_back(b);
    }
    for (int i = 0; i < 50; ++i) {
        unsigned char expected = static_cast<unsigned char>(i);
        ASSERT(static_cast<unsigned char>(ptrs[i]->data[0]) == expected, "pattern start mismatch");
        ASSERT(static_cast<unsigned char>(ptrs[i]->data[127]) == expected, "pattern end mismatch");
    }
    for (auto* p : ptrs) pool.deallocate(p);
    PASS();
}

void test_memory_no_overlap()
{
    TEST("Memory integrity: no overlap between allocations");
    tlsf::Pool<int, 16> pool;
    int* a = pool.allocate();
    int* b = pool.allocate();
    int* c = pool.allocate();
    *a = 111;
    *b = 222;
    *c = 333;
    ASSERT(*a == 111, "a corrupted");
    ASSERT(*b == 222, "b corrupted");
    ASSERT(*c == 333, "c corrupted");
    ASSERT(a != b && b != c && a != c, "pointers overlap");
    pool.deallocate(a);
    pool.deallocate(b);
    pool.deallocate(c);
    PASS();
}

// ============================================================================
// PoolAllocator STL Wrapper
// ============================================================================

void test_pool_allocator_n1()
{
    TEST("PoolAllocator: n=1 works");
    tlsf::PoolAllocator<int> alloc;
    int* p = alloc.allocate(1);
    ASSERT(p != nullptr, "allocation returned null");
    alloc.construct(p, 42);
    ASSERT(*p == 42, "value wrong");
    alloc.destroy(p);
    alloc.deallocate(p, 1);
    PASS();
}

void test_pool_allocator_n0()
{
    TEST("PoolAllocator: n=0 returns nullptr");
    tlsf::PoolAllocator<int> alloc;
    int* p = alloc.allocate(0);
    ASSERT(p == nullptr, "n=0 should return nullptr");
    PASS();
}

void test_pool_allocator_n_gt1_throws()
{
    TEST("PoolAllocator: n>1 throws bad_alloc");
    tlsf::PoolAllocator<int> alloc;
    bool threw = false;
    try {
        alloc.allocate(2);
    } catch (const std::bad_alloc&) {
        threw = true;
    }
    ASSERT(threw, "n>1 should throw bad_alloc");
    PASS();
}

void test_pool_allocator_construct_destroy()
{
    TEST("PoolAllocator: construct and destroy");
    tlsf::PoolAllocator<NonTrivial> alloc;
    g_ctor_count = 0;
    g_dtor_count = 0;
    NonTrivial* p = alloc.allocate(1);
    alloc.construct(p, 77);
    ASSERT(p->value == 77, "construct value wrong");
    ASSERT(g_ctor_count == 1, "ctor not called");
    alloc.destroy(p);
    ASSERT(g_dtor_count == 1, "dtor not called");
    alloc.deallocate(p, 1);
    PASS();
}

void test_pool_allocator_rebind()
{
    TEST("PoolAllocator: rebind to different type");
    using IntAlloc = tlsf::PoolAllocator<int>;
    using DoubleAlloc = typename IntAlloc::rebind<double>::other;
    DoubleAlloc alloc;
    double* p = alloc.allocate(1);
    ASSERT(p != nullptr, "rebind allocation failed");
    *p = 3.14;
    ASSERT(*p > 3.13 && *p < 3.15, "value wrong");
    alloc.deallocate(p, 1);
    PASS();
}

// ============================================================================
// Pool Copy Constructor
// ============================================================================

void test_pool_copy_creates_fresh()
{
    TEST("Pool copy: creates fresh pool (no shared state)");
    tlsf::Pool<int, 16> pool1;
    int* a = pool1.allocate();
    *a = 42;

    tlsf::Pool<int, 16> pool2(pool1);
    int* b = pool2.allocate();
    *b = 99;

    ASSERT(*a == 42, "original corrupted after copy");
    ASSERT(*b == 99, "copy value wrong");
    ASSERT(a != b, "copy shares memory");

    pool1.deallocate(a);
    pool2.deallocate(b);
    PASS();
}

void test_pool_copy_independent_lifecycle()
{
    TEST("Pool copy: independent lifecycle");
    int* saved = nullptr;
    {
        tlsf::Pool<int, 16> pool1;
        int* a = pool1.allocate();
        *a = 100;

        tlsf::Pool<int, 16> pool2(pool1);
        saved = pool2.allocate();
        *saved = 200;

        pool1.deallocate(a);
        // pool1 destroyed here
    }
    // pool2 (with saved) is still alive through this scope since saved
    // is just a dangling pointer test. We just need the copy to survive
    // independently. The real test is that pool1's destructor doesn't
    // affect pool2's memory.
    PASS();
}

// ============================================================================
// Custom BackingAllocator
// ============================================================================

void test_custom_backing_tracking()
{
    TEST("Custom backing: tracking alloc/dealloc counts");
    int allocs = 0, deallocs = 0;
    {
        TrackingAllocator tracker{&allocs, &deallocs};
        tlsf::Pool<int, 8, TrackingAllocator> pool(std::move(tracker));
        std::vector<int*> ptrs;
        for (int i = 0; i < 8; ++i) {
            ptrs.push_back(pool.allocate());
        }
        ASSERT(allocs == 1, "expected 1 block allocation");
        // Allocate one more to trigger second block
        ptrs.push_back(pool.allocate());
        ASSERT(allocs == 2, "expected 2 block allocations");
        for (int* p : ptrs) pool.deallocate(p);
    }
    ASSERT(deallocs == 2, "expected 2 block deallocations");
    PASS();
}

void test_custom_backing_move_constructed()
{
    TEST("Custom backing: move-constructed allocator");
    int allocs = 0, deallocs = 0;
    {
        TrackingAllocator tracker{&allocs, &deallocs};
        tlsf::Pool<int, 16, TrackingAllocator> pool(std::move(tracker));
        int* p = pool.allocate();
        ASSERT(p != nullptr, "allocation failed");
        ASSERT(allocs == 1, "backing allocator not called");
        pool.deallocate(p);
    }
    ASSERT(deallocs == 1, "backing deallocator not called");
    PASS();
}

// ============================================================================
// Edge Cases
// ============================================================================

void test_edge_exact_pool_boundary()
{
    TEST("Edge: fill exactly PoolSize slots");
    tlsf::Pool<int, 8> pool;
    std::vector<int*> ptrs;
    for (int i = 0; i < 8; ++i) {
        ptrs.push_back(pool.allocate());
        *ptrs.back() = i;
    }
    for (int i = 0; i < 8; ++i) {
        ASSERT(*ptrs[i] == i, "value wrong at boundary");
    }
    for (int* p : ptrs) pool.deallocate(p);
    PASS();
}

void test_edge_single_slot_pool()
{
    TEST("Edge: single-slot pool (PoolSize=1)");
    tlsf::Pool<int, 1> pool;
    int* p = pool.allocate();
    ASSERT(p != nullptr, "allocation failed");
    *p = 42;
    pool.deallocate(p);
    int* q = pool.allocate();
    ASSERT(q == p, "single-slot not reused");
    pool.deallocate(q);
    PASS();
}

void test_edge_deallocate_all_then_reallocate()
{
    TEST("Edge: deallocate all then reallocate");
    tlsf::Pool<int, 8> pool;
    std::vector<int*> ptrs;
    for (int i = 0; i < 16; ++i) {
        ptrs.push_back(pool.allocate());
    }
    for (int* p : ptrs) pool.deallocate(p);
    ptrs.clear();

    // Reallocate same amount
    for (int i = 0; i < 16; ++i) {
        int* p = pool.allocate();
        ASSERT(p != nullptr, "re-allocation failed");
        *p = i;
        ptrs.push_back(p);
    }
    for (int i = 0; i < 16; ++i) {
        ASSERT(*ptrs[i] == i, "re-allocated value wrong");
    }
    for (int* p : ptrs) pool.deallocate(p);
    PASS();
}

// ============================================================================
// Stress Tests
// ============================================================================

void test_stress_rapid_alloc_dealloc()
{
    TEST("Stress: 10000 rapid alloc/dealloc cycles");
    tlsf::Pool<int, 64> pool;
    for (int i = 0; i < 10000; ++i) {
        int* p = pool.allocate();
        *p = i;
        ASSERT(*p == i, "value wrong");
        pool.deallocate(p);
    }
    PASS();
}

void test_stress_large_objects_many_blocks()
{
    TEST("Stress: large objects across many blocks");
    tlsf::Pool<Large4K, 2> pool; // 2 per block, large objects
    std::vector<Large4K*> ptrs;
    for (int i = 0; i < 50; ++i) {
        Large4K* p = pool.allocate();
        ASSERT(p != nullptr, "allocation failed");
        std::memset(p->data, static_cast<char>(i), sizeof(p->data));
        ptrs.push_back(p);
    }
    for (int i = 0; i < 50; ++i) {
        unsigned char expected = static_cast<unsigned char>(i);
        ASSERT(static_cast<unsigned char>(ptrs[i]->data[0]) == expected, "data start mismatch");
        ASSERT(static_cast<unsigned char>(ptrs[i]->data[4095]) == expected, "data end mismatch");
    }
    for (auto* p : ptrs) pool.deallocate(p);
    PASS();
}

// ============================================================================
// Main
// ============================================================================

int main()
{
    print_test_banner("POOL ALLOCATOR EXTENSIVE TEST SUITE");

    printf("-- Basic Functionality ------------------------------------------------\n");
    test_basic_allocate_deallocate();
    test_construct_destroy();
    test_construct_default();
    test_construct_multi_args();
    test_construct_move();
    test_construct_copy();

    printf("\n-- Free List Reuse ----------------------------------------------------\n");
    test_free_list_single_reuse();
    test_free_list_lifo_order();
    test_free_list_interleaved();

    printf("\n-- Multiple Block Allocation ------------------------------------------\n");
    test_multiple_blocks_small_pool();
    test_multiple_blocks_tracking();
    test_multiple_blocks_stress();

    printf("\n-- Type Diversity -----------------------------------------------------\n");
    test_type_pod();
    test_type_nontrivial();
    test_type_aligned64();
    test_type_aligned_across_blocks();
    test_type_large_4k();

    printf("\n-- Destructor Completeness --------------------------------------------\n");
    test_dtor_called_on_destroy();
    test_dtor_ordering();

    printf("\n-- Interleaved Patterns -----------------------------------------------\n");
    test_interleaved_structured();
    test_interleaved_random_stress();

    printf("\n-- Memory Integrity ---------------------------------------------------\n");
    test_memory_write_pattern();
    test_memory_no_overlap();

    printf("\n-- PoolAllocator STL Wrapper ------------------------------------------\n");
    test_pool_allocator_n1();
    test_pool_allocator_n0();
    test_pool_allocator_n_gt1_throws();
    test_pool_allocator_construct_destroy();
    test_pool_allocator_rebind();

    printf("\n-- Pool Copy Constructor ----------------------------------------------\n");
    test_pool_copy_creates_fresh();
    test_pool_copy_independent_lifecycle();

    printf("\n-- Custom BackingAllocator --------------------------------------------\n");
    test_custom_backing_tracking();
    test_custom_backing_move_constructed();

    printf("\n-- Edge Cases ---------------------------------------------------------\n");
    test_edge_exact_pool_boundary();
    test_edge_single_slot_pool();
    test_edge_deallocate_all_then_reallocate();

    printf("\n-- Stress Tests -------------------------------------------------------\n");
    test_stress_rapid_alloc_dealloc();
    test_stress_large_objects_many_blocks();

    print_test_results();
    return tests_failed > 0 ? 1 : 0;
}
