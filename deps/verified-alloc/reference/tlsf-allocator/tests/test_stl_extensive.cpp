// Extensive STL Container Tests with TLSF Allocator
// Tests all major STL containers with custom TLSF allocation

#include "test_common.hpp"
#include <tlsf/allocator.hpp>
#include <algorithm>
#include <list>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <deque>

// Custom allocator types for testing
template <typename T>
using TlsfList = std::list<T, tlsf::StdAllocator<T>>;

template <typename K, typename V>
using TlsfMap = std::map<K, V, std::less<K>, tlsf::StdAllocator<std::pair<const K, V>>>;

template <typename T>
using TlsfSet = std::set<T, std::less<T>, tlsf::StdAllocator<T>>;

template <typename T>
using TlsfMultiset = std::multiset<T, std::less<T>, tlsf::StdAllocator<T>>;

// ============================================================================
// Vector Tests
// ============================================================================

void test_vector_basic_operations()
{
    TEST("Vector: basic operations");

    tlsf::Vector<int> vec;
    for (int i = 0; i < 1000; ++i) {
        vec.push_back(i);
    }

    ASSERT(vec.size() == 1000, "wrong size");
    ASSERT(vec[500] == 500, "wrong element");
    ASSERT(vec.front() == 0, "wrong front");
    ASSERT(vec.back() == 999, "wrong back");
    PASS();
}

void test_vector_reserve_resize()
{
    TEST("Vector: reserve and resize");

    tlsf::Vector<int> vec;
    vec.reserve(10000);
    ASSERT(vec.capacity() >= 10000, "reserve failed");

    vec.resize(5000, 42);
    ASSERT(vec.size() == 5000, "resize failed");
    ASSERT(vec[4999] == 42, "resize value wrong");
    PASS();
}

void test_vector_insert_erase()
{
    TEST("Vector: insert and erase");

    tlsf::Vector<int> vec = {1, 2, 3, 4, 5};
    vec.insert(vec.begin() + 2, 100);
    ASSERT(vec[2] == 100, "insert failed");
    ASSERT(vec.size() == 6, "size after insert wrong");

    vec.erase(vec.begin() + 2);
    ASSERT(vec[2] == 3, "erase failed");
    ASSERT(vec.size() == 5, "size after erase wrong");
    PASS();
}

void test_vector_copy_move()
{
    TEST("Vector: copy and move semantics");

    tlsf::Vector<int> vec1 = {1, 2, 3, 4, 5};

    // Copy
    tlsf::Vector<int> vec2 = vec1;
    ASSERT(vec2.size() == 5 && vec2[0] == 1, "copy failed");

    // Move
    tlsf::Vector<int> vec3 = std::move(vec1);
    ASSERT(vec3.size() == 5 && vec3[4] == 5, "move failed");
    PASS();
}

void test_vector_with_strings()
{
    TEST("Vector: with std::string elements");

    tlsf::Vector<std::string> vec;
    for (int i = 0; i < 500; ++i) {
        vec.push_back("string_" + std::to_string(i));
    }

    ASSERT(vec.size() == 500, "wrong size");
    ASSERT(vec[250] == "string_250", "wrong string");

    vec.clear();
    ASSERT(vec.empty(), "clear failed");
    PASS();
}

void test_vector_algorithms()
{
    TEST("Vector: STL algorithms");

    tlsf::Vector<int> vec(1000);
    std::iota(vec.begin(), vec.end(), 0);
    std::reverse(vec.begin(), vec.end());

    ASSERT(vec[0] == 999, "reverse failed");

    std::sort(vec.begin(), vec.end());
    ASSERT(vec[0] == 0 && vec[999] == 999, "sort failed");

    auto it = std::find(vec.begin(), vec.end(), 500);
    ASSERT(it != vec.end() && *it == 500, "find failed");
    PASS();
}

// ============================================================================
// Deque Tests
// ============================================================================

void test_deque_basic_operations()
{
    TEST("Deque: basic operations");

    tlsf::Deque<int> deq;
    for (int i = 0; i < 500; ++i) {
        deq.push_back(i);
        deq.push_front(-i);
    }

    ASSERT(deq.size() == 1000, "wrong size");
    ASSERT(deq.front() == -499, "wrong front");
    ASSERT(deq.back() == 499, "wrong back");
    PASS();
}

void test_deque_random_access()
{
    TEST("Deque: random access");

    tlsf::Deque<int> deq;
    for (int i = 0; i < 1000; ++i) {
        deq.push_back(i);
    }

    for (int i = 0; i < 1000; ++i) {
        ASSERT(deq[i] == i, "random access failed");
    }
    PASS();
}

void test_deque_insert_erase()
{
    TEST("Deque: insert and erase");

    tlsf::Deque<int> deq = {1, 2, 3, 4, 5};
    deq.insert(deq.begin() + 2, 100);
    // After insert: {1, 2, 100, 3, 4, 5}
    ASSERT(deq[2] == 100, "insert failed");

    deq.erase(deq.begin(), deq.begin() + 3);
    // After erase: {3, 4, 5}
    ASSERT(deq.front() == 3, "erase range failed");
    PASS();
}

// ============================================================================
// Queue Tests
// ============================================================================

void test_queue_basic_operations()
{
    TEST("Queue: basic FIFO operations");

    tlsf::Queue<int> queue;
    for (int i = 0; i < 1000; ++i) {
        queue.push(i);
    }

    ASSERT(queue.size() == 1000, "wrong size");
    ASSERT(queue.front() == 0, "wrong front");
    ASSERT(queue.back() == 999, "wrong back");

    for (int i = 0; i < 500; ++i) {
        ASSERT(queue.front() == i, "FIFO order wrong");
        queue.pop();
    }

    ASSERT(queue.size() == 500, "size after pop wrong");
    PASS();
}

void test_queue_with_objects()
{
    TEST("Queue: with complex objects");

    struct Task {
        int id;
        std::string name;
        double priority;
    };

    tlsf::Queue<Task> queue;
    for (int i = 0; i < 100; ++i) {
        queue.push({i, "task_" + std::to_string(i), i * 0.5});
    }

    ASSERT(queue.front().id == 0, "wrong front id");
    ASSERT(queue.front().name == "task_0", "wrong front name");
    PASS();
}

// ============================================================================
// Unordered Map Tests
// ============================================================================

void test_unordered_map_basic()
{
    TEST("UnorderedMap: basic operations");

    tlsf::UnorderedMap<std::string, int> map;
    for (int i = 0; i < 1000; ++i) {
        map["key_" + std::to_string(i)] = i;
    }

    ASSERT(map.size() == 1000, "wrong size");
    ASSERT(map["key_500"] == 500, "wrong value");
    ASSERT(map.count("key_999") == 1, "key not found");
    ASSERT(map.count("nonexistent") == 0, "found nonexistent key");
    PASS();
}

void test_unordered_map_iteration()
{
    TEST("UnorderedMap: iteration");

    tlsf::UnorderedMap<int, int> map;
    for (int i = 0; i < 100; ++i) {
        map[i] = i * i;
    }

    int sum = 0;
    for (const auto& [key, value] : map) {
        sum += key;
    }
    ASSERT(sum == 4950, "iteration sum wrong"); // sum of 0..99
    PASS();
}

void test_unordered_map_erase()
{
    TEST("UnorderedMap: erase operations");

    tlsf::UnorderedMap<int, int> map;
    for (int i = 0; i < 100; ++i) {
        map[i] = i;
    }

    map.erase(50);
    ASSERT(map.count(50) == 0, "erase failed");
    ASSERT(map.size() == 99, "size after erase wrong");

    auto it = map.find(25);
    ASSERT(it != map.end(), "find failed");
    map.erase(it);
    ASSERT(map.count(25) == 0, "erase by iterator failed");
    PASS();
}

// ============================================================================
// List Tests
// ============================================================================

void test_list_basic_operations()
{
    TEST("List: basic operations");

    TlsfList<int> list;
    for (int i = 0; i < 500; ++i) {
        list.push_back(i);
        list.push_front(-i);
    }

    ASSERT(list.size() == 1000, "wrong size");
    ASSERT(list.front() == -499, "wrong front");
    ASSERT(list.back() == 499, "wrong back");
    PASS();
}

void test_list_splice()
{
    TEST("List: splice operations");

    TlsfList<int> list1 = {1, 2, 3};
    TlsfList<int> list2 = {4, 5, 6};

    list1.splice(list1.end(), list2);
    ASSERT(list1.size() == 6, "splice failed");
    ASSERT(list2.empty(), "source list not empty after splice");
    PASS();
}

void test_list_sort_unique()
{
    TEST("List: sort and unique");

    TlsfList<int> list = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5};
    list.sort();

    auto it = list.begin();
    ASSERT(*it == 1, "sort failed");

    list.unique();
    ASSERT(list.size() == 7, "unique failed"); // 1,2,3,4,5,6,9
    PASS();
}

// ============================================================================
// Map Tests
// ============================================================================

void test_map_basic_operations()
{
    TEST("Map: basic ordered operations");

    TlsfMap<int, std::string> map;
    for (int i = 100; i > 0; --i) {
        map[i] = "value_" + std::to_string(i);
    }

    ASSERT(map.size() == 100, "wrong size");

    // Check ordering
    auto it = map.begin();
    ASSERT(it->first == 1, "not sorted");
    PASS();
}

void test_map_range_operations()
{
    TEST("Map: range operations");

    TlsfMap<int, int> map;
    for (int i = 0; i < 100; ++i) {
        map[i] = i * 2;
    }

    auto lower = map.lower_bound(25);
    auto upper = map.upper_bound(75);

    ASSERT(lower->first == 25, "lower_bound failed");
    ASSERT(upper->first == 76, "upper_bound failed");

    int count = 0;
    for (auto it = lower; it != upper; ++it) {
        count++;
    }
    ASSERT(count == 51, "range iteration wrong"); // 25..75 inclusive
    PASS();
}

// ============================================================================
// Set Tests
// ============================================================================

void test_set_basic_operations()
{
    TEST("Set: basic operations");

    TlsfSet<int> set;
    for (int i = 0; i < 1000; ++i) {
        set.insert(i);
        set.insert(i); // Duplicate
    }

    ASSERT(set.size() == 1000, "duplicates not filtered");
    ASSERT(set.count(500) == 1, "count failed");
    ASSERT(set.find(999) != set.end(), "find failed");
    PASS();
}

void test_set_operations()
{
    TEST("Set: set operations (via algorithms)");

    TlsfSet<int> set1 = {1, 2, 3, 4, 5};
    TlsfSet<int> set2 = {4, 5, 6, 7, 8};

    tlsf::Vector<int> intersection;
    std::set_intersection(set1.begin(), set1.end(),
                          set2.begin(), set2.end(),
                          std::back_inserter(intersection));

    ASSERT(intersection.size() == 2, "intersection wrong"); // 4, 5
    ASSERT(intersection[0] == 4 && intersection[1] == 5, "intersection values wrong");
    PASS();
}

void test_multiset_operations()
{
    TEST("Multiset: allows duplicates");

    TlsfMultiset<int> mset;
    for (int i = 0; i < 100; ++i) {
        mset.insert(42);
        mset.insert(i);
    }

    ASSERT(mset.count(42) == 101, "multiset duplicate count wrong"); // 100 + 1 from loop
    ASSERT(mset.size() == 200, "multiset size wrong");
    PASS();
}

// ============================================================================
// Smart Pointer Tests
// ============================================================================

void test_unique_ptr_basic()
{
    TEST("UniquePtr: basic operations");

    static int destructor_count = 0;
    struct Counter {
        int value;
        Counter(int v) : value(v) {}
        ~Counter() { destructor_count++; }
    };
    destructor_count = 0;

    {
        auto ptr = tlsf::make_unique<Counter>(42);
        ASSERT(ptr->value == 42, "value wrong");
    }

    ASSERT(destructor_count == 1, "destructor not called");
    PASS();
}

void test_unique_ptr_array()
{
    TEST("UniquePtr: array allocation");

    auto arr = tlsf::make_unique_array<int>(1000);
    for (int i = 0; i < 1000; ++i) {
        arr.get()[i] = i * 2;
    }

    int sum = 0;
    for (int i = 0; i < 1000; ++i) {
        sum += arr.get()[i];
    }
    ASSERT(sum == 999000, "array values wrong"); // sum of 0,2,4,...,1998
    PASS();
}

void test_unique_ptr_move()
{
    TEST("UniquePtr: move semantics");

    auto ptr1 = tlsf::make_unique<std::string>("hello");
    auto ptr2 = std::move(ptr1);

    ASSERT(ptr1.get() == nullptr, "source not null after move");
    ASSERT(*ptr2 == "hello", "value lost after move");
    PASS();
}

// ============================================================================
// Nested Container Tests
// ============================================================================

void test_vector_of_vectors()
{
    TEST("Nested: vector of vectors");

    tlsf::Vector<tlsf::Vector<int>> matrix;
    for (int i = 0; i < 100; ++i) {
        tlsf::Vector<int> row;
        for (int j = 0; j < 100; ++j) {
            row.push_back(i * 100 + j);
        }
        matrix.push_back(std::move(row));
    }

    ASSERT(matrix.size() == 100, "wrong rows");
    ASSERT(matrix[50][50] == 5050, "wrong element");
    PASS();
}

void test_map_of_vectors()
{
    TEST("Nested: map of vectors");

    tlsf::UnorderedMap<std::string, tlsf::Vector<int>> data;

    for (int i = 0; i < 50; ++i) {
        std::string key = "group_" + std::to_string(i);
        data[key] = tlsf::Vector<int>();
        for (int j = 0; j < 20; ++j) {
            data[key].push_back(j);
        }
    }

    ASSERT(data.size() == 50, "wrong map size");
    ASSERT(data["group_25"].size() == 20, "wrong vector size");
    PASS();
}

// ============================================================================
// Stress Tests
// ============================================================================

void test_heavy_container_usage()
{
    TEST("Stress: heavy mixed container usage");

    std::mt19937 rng(42);
    tlsf::Vector<int> vec;
    tlsf::Deque<int> deq;
    tlsf::UnorderedMap<int, int> map;
    TlsfSet<int> set;

    for (int i = 0; i < 10000; ++i) {
        int op = rng() % 4;
        int val = rng() % 1000;

        switch (op) {
            case 0: vec.push_back(val); break;
            case 1: deq.push_back(val); break;
            case 2: map[val] = val * 2; break;
            case 3: set.insert(val); break;
        }
    }

    ASSERT(vec.size() + deq.size() + map.size() + set.size() > 0, "no elements added");
    PASS();
}

void test_container_clear_reuse()
{
    TEST("Stress: clear and reuse cycle");

    tlsf::Vector<int> vec;

    for (int cycle = 0; cycle < 100; ++cycle) {
        for (int i = 0; i < 1000; ++i) {
            vec.push_back(i);
        }
        ASSERT(vec.size() == 1000, "fill failed");

        vec.clear();
        ASSERT(vec.empty(), "clear failed");
    }
    PASS();
}

// ============================================================================
// Global Allocator Stats
// ============================================================================

void test_global_allocator_stats()
{
    TEST("GlobalAllocator: stats tracking");
    const auto& stats = tlsf::DefaultGlobalAllocator::get_stats();
    ASSERT(stats.allocation_count > 0, "no allocations recorded");
    double util = tlsf::DefaultGlobalAllocator::get_utilization();
    ASSERT(util >= 0.0, "utilization negative");
    PASS();
}

// ============================================================================
// Main
// ============================================================================

int main()
{
    print_test_banner("STL CONTAINERS WITH TLSF - EXTENSIVE TESTS");

    printf("-- Vector -------------------------------------------------------------\n");
    test_vector_basic_operations();
    test_vector_reserve_resize();
    test_vector_insert_erase();
    test_vector_copy_move();
    test_vector_with_strings();
    test_vector_algorithms();

    printf("\n-- Deque --------------------------------------------------------------\n");
    test_deque_basic_operations();
    test_deque_random_access();
    test_deque_insert_erase();

    printf("\n-- Queue --------------------------------------------------------------\n");
    test_queue_basic_operations();
    test_queue_with_objects();

    printf("\n-- Unordered Map ------------------------------------------------------\n");
    test_unordered_map_basic();
    test_unordered_map_iteration();
    test_unordered_map_erase();

    printf("\n-- List ---------------------------------------------------------------\n");
    test_list_basic_operations();
    test_list_splice();
    test_list_sort_unique();

    printf("\n-- Map ----------------------------------------------------------------\n");
    test_map_basic_operations();
    test_map_range_operations();

    printf("\n-- Set ----------------------------------------------------------------\n");
    test_set_basic_operations();
    test_set_operations();
    test_multiset_operations();

    printf("\n-- Smart Pointers -----------------------------------------------------\n");
    test_unique_ptr_basic();
    test_unique_ptr_array();
    test_unique_ptr_move();

    printf("\n-- Nested Containers --------------------------------------------------\n");
    test_vector_of_vectors();
    test_map_of_vectors();

    printf("\n-- Stress Tests -------------------------------------------------------\n");
    test_heavy_container_usage();
    test_container_clear_reuse();

    printf("\n-- Global Allocator ---------------------------------------------------\n");
    test_global_allocator_stats();

    print_test_results();
    return tests_failed > 0 ? 1 : 0;
}
