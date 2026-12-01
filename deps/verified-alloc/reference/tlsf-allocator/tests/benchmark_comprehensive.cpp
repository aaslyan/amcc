// Comprehensive Benchmark Suite for TLSF Allocator
// Compares TLSF vs standard allocation across various scenarios

#include <tlsf/allocator.hpp>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <iomanip>
#include <list>
#include <map>
#include <memory>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using Clock = std::chrono::high_resolution_clock;
using Duration = std::chrono::duration<double, std::milli>;

// ============================================================================
// Benchmark Result Storage
// ============================================================================

struct BenchmarkResult {
    std::string name;
    double std_time_ms;
    double tlsf_time_ms;
    size_t operations;

    double speedup() const {
        return std_time_ms / tlsf_time_ms;
    }

    double std_ops_per_sec() const {
        return operations / (std_time_ms / 1000.0);
    }

    double tlsf_ops_per_sec() const {
        return operations / (tlsf_time_ms / 1000.0);
    }
};

std::vector<BenchmarkResult> results;

// ============================================================================
// Utility Functions
// ============================================================================

template <typename Func>
double measure(Func&& func, int warmup_runs = 2, int measured_runs = 5)
{
    // Warmup
    for (int i = 0; i < warmup_runs; ++i) {
        func();
    }

    // Measure
    double total_ms = 0;
    for (int i = 0; i < measured_runs; ++i) {
        auto start = Clock::now();
        func();
        auto end = Clock::now();
        total_ms += Duration(end - start).count();
    }

    return total_ms / measured_runs;
}

void print_header(const char* title)
{
    printf("\n");
    printf("┌──────────────────────────────────────────────────────────────────────────────┐\n");
    printf("│ %-76s │\n", title);
    printf("└──────────────────────────────────────────────────────────────────────────────┘\n");
}

void print_table_header()
{
    printf("┌────────────────────────────────┬────────────┬────────────┬──────────┬─────────┐\n");
    printf("│ %-30s │ %10s │ %10s │ %8s │ %7s │\n",
           "Benchmark", "Std (ms)", "TLSF (ms)", "Speedup", "Winner");
    printf("├────────────────────────────────┼────────────┼────────────┼──────────┼─────────┤\n");
}

void print_table_row(const BenchmarkResult& r)
{
    const char* winner = r.speedup() > 1.05 ? "TLSF" : (r.speedup() < 0.95 ? "Std" : "Tie");
    const char* color = r.speedup() > 1.05 ? "\033[32m" : (r.speedup() < 0.95 ? "\033[31m" : "\033[33m");

    printf("│ %-30s │ %10.2f │ %10.2f │ %s%7.2fx\033[0m │ %s%-7s\033[0m │\n",
           r.name.c_str(), r.std_time_ms, r.tlsf_time_ms,
           color, r.speedup(), color, winner);
}

void print_table_footer()
{
    printf("└────────────────────────────────┴────────────┴────────────┴──────────┴─────────┘\n");
}

void print_throughput_table()
{
    printf("\n");
    printf("┌────────────────────────────────┬──────────────────┬──────────────────┐\n");
    printf("│ %-30s │ %16s │ %16s │\n", "Benchmark", "Std (ops/sec)", "TLSF (ops/sec)");
    printf("├────────────────────────────────┼──────────────────┼──────────────────┤\n");

    for (const auto& r : results) {
        printf("│ %-30s │ %16.0f │ %16.0f │\n",
               r.name.c_str(), r.std_ops_per_sec(), r.tlsf_ops_per_sec());
    }

    printf("└────────────────────────────────┴──────────────────┴──────────────────┘\n");
}

// ============================================================================
// Raw Allocation Benchmarks
// ============================================================================

void bench_small_allocations()
{
    constexpr int N = 100000;
    constexpr size_t SIZE = 64;

    BenchmarkResult result;
    result.name = "Small allocs (64B)";
    result.operations = N;

    // Standard allocator
    result.std_time_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(malloc(SIZE));
        }
        for (void* p : ptrs) {
            free(p);
        }
    });

    // TLSF allocator
    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    result.tlsf_time_ms = measure([&]() {
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(alloc.allocate(SIZE));
        }
        for (void* p : ptrs) {
            alloc.deallocate(p);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_medium_allocations()
{
    constexpr int N = 50000;
    constexpr size_t SIZE = 1024;

    BenchmarkResult result;
    result.name = "Medium allocs (1KB)";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(malloc(SIZE));
        }
        for (void* p : ptrs) {
            free(p);
        }
    });

    constexpr size_t POOL_SIZE = 128 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    result.tlsf_time_ms = measure([&]() {
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(alloc.allocate(SIZE));
        }
        for (void* p : ptrs) {
            alloc.deallocate(p);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_large_allocations()
{
    constexpr int N = 10000;
    constexpr size_t SIZE = 16384;

    BenchmarkResult result;
    result.name = "Large allocs (16KB)";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(malloc(SIZE));
        }
        for (void* p : ptrs) {
            free(p);
        }
    });

    constexpr size_t POOL_SIZE = 256 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    result.tlsf_time_ms = measure([&]() {
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(alloc.allocate(SIZE));
        }
        for (void* p : ptrs) {
            alloc.deallocate(p);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_mixed_sizes()
{
    constexpr int N = 50000;
    std::mt19937 rng(42);
    std::vector<size_t> sizes;
    for (int i = 0; i < N; ++i) {
        sizes.push_back(16 + (rng() % 8192));
    }

    BenchmarkResult result;
    result.name = "Mixed sizes (16B-8KB)";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(malloc(sizes[i]));
        }
        for (void* p : ptrs) {
            free(p);
        }
    });

    constexpr size_t POOL_SIZE = 512 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    result.tlsf_time_ms = measure([&]() {
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(alloc.allocate(sizes[i]));
        }
        for (void* p : ptrs) {
            alloc.deallocate(p);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_interleaved()
{
    constexpr int N = 100000;
    std::mt19937 rng(123);

    BenchmarkResult result;
    result.name = "Interleaved alloc/free";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(1000);
        std::mt19937 local_rng(123);
        for (int i = 0; i < N; ++i) {
            if (ptrs.empty() || (local_rng() % 2 == 0 && ptrs.size() < 500)) {
                ptrs.push_back(malloc(64 + (local_rng() % 1024)));
            } else {
                size_t idx = local_rng() % ptrs.size();
                free(ptrs[idx]);
                ptrs[idx] = ptrs.back();
                ptrs.pop_back();
            }
        }
        for (void* p : ptrs) free(p);
    });

    constexpr size_t POOL_SIZE = 64 * 1024 * 1024;
    auto pool = std::make_unique<char[]>(POOL_SIZE);

    result.tlsf_time_ms = measure([&]() {
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(1000);
        std::mt19937 local_rng(123);
        for (int i = 0; i < N; ++i) {
            if (ptrs.empty() || (local_rng() % 2 == 0 && ptrs.size() < 500)) {
                ptrs.push_back(alloc.allocate(64 + (local_rng() % 1024)));
            } else {
                size_t idx = local_rng() % ptrs.size();
                alloc.deallocate(ptrs[idx]);
                ptrs[idx] = ptrs.back();
                ptrs.pop_back();
            }
        }
        for (void* p : ptrs) alloc.deallocate(p);
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Vector Benchmarks
// ============================================================================

void bench_vector_push_back()
{
    constexpr int N = 1000000;

    BenchmarkResult result;
    result.name = "Vector push_back";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<int> vec;
        for (int i = 0; i < N; ++i) {
            vec.push_back(i);
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Vector<int> vec;
        for (int i = 0; i < N; ++i) {
            vec.push_back(i);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_vector_insert_middle()
{
    constexpr int N = 10000;

    BenchmarkResult result;
    result.name = "Vector insert (middle)";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<int> vec;
        for (int i = 0; i < N; ++i) {
            vec.insert(vec.begin() + vec.size() / 2, i);
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Vector<int> vec;
        for (int i = 0; i < N; ++i) {
            vec.insert(vec.begin() + vec.size() / 2, i);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_vector_strings()
{
    constexpr int N = 100000;

    BenchmarkResult result;
    result.name = "Vector<string> push_back";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<std::string> vec;
        for (int i = 0; i < N; ++i) {
            vec.push_back("string_value_" + std::to_string(i));
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Vector<std::string> vec;
        for (int i = 0; i < N; ++i) {
            vec.push_back("string_value_" + std::to_string(i));
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Deque Benchmarks
// ============================================================================

void bench_deque_push()
{
    constexpr int N = 500000;

    BenchmarkResult result;
    result.name = "Deque push front+back";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::deque<int> deq;
        for (int i = 0; i < N / 2; ++i) {
            deq.push_back(i);
            deq.push_front(-i);
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Deque<int> deq;
        for (int i = 0; i < N / 2; ++i) {
            deq.push_back(i);
            deq.push_front(-i);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Map Benchmarks
// ============================================================================

void bench_unordered_map_insert()
{
    constexpr int N = 100000;

    BenchmarkResult result;
    result.name = "UnorderedMap insert";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::unordered_map<int, int> map;
        for (int i = 0; i < N; ++i) {
            map[i] = i * 2;
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::UnorderedMap<int, int> map;
        for (int i = 0; i < N; ++i) {
            map[i] = i * 2;
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_unordered_map_lookup()
{
    constexpr int N = 100000;
    constexpr int LOOKUPS = 1000000;

    // Pre-populate maps
    std::unordered_map<int, int> std_map;
    tlsf::UnorderedMap<int, int> tlsf_map;
    for (int i = 0; i < N; ++i) {
        std_map[i] = i;
        tlsf_map[i] = i;
    }

    std::mt19937 rng(42);
    std::vector<int> keys;
    for (int i = 0; i < LOOKUPS; ++i) {
        keys.push_back(rng() % N);
    }

    BenchmarkResult result;
    result.name = "UnorderedMap lookup";
    result.operations = LOOKUPS;

    result.std_time_ms = measure([&]() {
        volatile int sum = 0;
        for (int k : keys) {
            sum += std_map[k];
        }
    });

    result.tlsf_time_ms = measure([&]() {
        volatile int sum = 0;
        for (int k : keys) {
            sum += tlsf_map[k];
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_map_ordered_insert()
{
    constexpr int N = 100000;

    BenchmarkResult result;
    result.name = "Map (ordered) insert";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::map<int, int> map;
        for (int i = 0; i < N; ++i) {
            map[i] = i * 2;
        }
    });

    using TlsfMap = std::map<int, int, std::less<int>, tlsf::StdAllocator<std::pair<const int, int>>>;
    result.tlsf_time_ms = measure([&]() {
        TlsfMap map;
        for (int i = 0; i < N; ++i) {
            map[i] = i * 2;
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// List Benchmarks
// ============================================================================

void bench_list_operations()
{
    constexpr int N = 100000;

    BenchmarkResult result;
    result.name = "List push front+back";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::list<int> lst;
        for (int i = 0; i < N / 2; ++i) {
            lst.push_back(i);
            lst.push_front(-i);
        }
    });

    using TlsfList = std::list<int, tlsf::StdAllocator<int>>;
    result.tlsf_time_ms = measure([&]() {
        TlsfList lst;
        for (int i = 0; i < N / 2; ++i) {
            lst.push_back(i);
            lst.push_front(-i);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Set Benchmarks
// ============================================================================

void bench_set_insert()
{
    constexpr int N = 100000;
    std::mt19937 rng(42);
    std::vector<int> values;
    for (int i = 0; i < N; ++i) {
        values.push_back(rng());
    }

    BenchmarkResult result;
    result.name = "Set insert (random)";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::set<int> s;
        for (int v : values) {
            s.insert(v);
        }
    });

    using TlsfSet = std::set<int, std::less<int>, tlsf::StdAllocator<int>>;
    result.tlsf_time_ms = measure([&]() {
        TlsfSet s;
        for (int v : values) {
            s.insert(v);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Complex Object Benchmarks
// ============================================================================

struct ComplexObject {
    int id;
    std::string name;
    std::vector<double> data;

    ComplexObject(int i) : id(i), name("object_" + std::to_string(i)), data(10, i * 0.5) {}
};

void bench_complex_objects()
{
    constexpr int N = 50000;

    BenchmarkResult result;
    result.name = "Vector<ComplexObject>";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::vector<ComplexObject> vec;
        for (int i = 0; i < N; ++i) {
            vec.emplace_back(i);
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Vector<ComplexObject> vec;
        for (int i = 0; i < N; ++i) {
            vec.emplace_back(i);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Real-World Simulation Benchmarks
// ============================================================================

void bench_message_queue_simulation()
{
    constexpr int N = 100000;

    struct Message {
        uint64_t id;
        uint32_t type;
        char payload[128];
    };

    BenchmarkResult result;
    result.name = "Message queue simulation";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::deque<Message> queue;
        for (int i = 0; i < N; ++i) {
            queue.push_back({(uint64_t)i, (uint32_t)(i % 10), {}});
            if (queue.size() > 100) {
                queue.pop_front();
            }
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::Deque<Message> queue;
        for (int i = 0; i < N; ++i) {
            queue.push_back({(uint64_t)i, (uint32_t)(i % 10), {}});
            if (queue.size() > 100) {
                queue.pop_front();
            }
        }
    });

    results.push_back(result);
    print_table_row(result);
}

void bench_cache_simulation()
{
    constexpr int N = 100000;
    constexpr int CACHE_SIZE = 1000;
    std::mt19937 rng(42);

    BenchmarkResult result;
    result.name = "LRU cache simulation";
    result.operations = N;

    result.std_time_ms = measure([&]() {
        std::unordered_map<int, std::string> cache;
        std::list<int> lru;
        std::mt19937 local_rng(42);

        for (int i = 0; i < N; ++i) {
            int key = local_rng() % (N / 10);
            if (cache.find(key) == cache.end()) {
                if (cache.size() >= CACHE_SIZE) {
                    cache.erase(lru.back());
                    lru.pop_back();
                }
                cache[key] = "value_" + std::to_string(key);
            }
            lru.push_front(key);
        }
    });

    result.tlsf_time_ms = measure([&]() {
        tlsf::UnorderedMap<int, std::string> cache;
        std::list<int, tlsf::StdAllocator<int>> lru;
        std::mt19937 local_rng(42);

        for (int i = 0; i < N; ++i) {
            int key = local_rng() % (N / 10);
            if (cache.find(key) == cache.end()) {
                if (cache.size() >= CACHE_SIZE) {
                    cache.erase(lru.back());
                    lru.pop_back();
                }
                cache[key] = "value_" + std::to_string(key);
            }
            lru.push_front(key);
        }
    });

    results.push_back(result);
    print_table_row(result);
}

// ============================================================================
// Summary Statistics
// ============================================================================

void print_summary()
{
    printf("\n");
    printf("╔══════════════════════════════════════════════════════════════════════════════╗\n");
    printf("║                              SUMMARY STATISTICS                              ║\n");
    printf("╚══════════════════════════════════════════════════════════════════════════════╝\n\n");

    int tlsf_wins = 0, std_wins = 0, ties = 0;
    double total_speedup = 0;
    double max_speedup = 0;
    std::string max_speedup_name;
    double min_speedup = 999;
    std::string min_speedup_name;

    for (const auto& r : results) {
        double speedup = r.speedup();
        total_speedup += speedup;

        if (speedup > 1.05) tlsf_wins++;
        else if (speedup < 0.95) std_wins++;
        else ties++;

        if (speedup > max_speedup) {
            max_speedup = speedup;
            max_speedup_name = r.name;
        }
        if (speedup < min_speedup) {
            min_speedup = speedup;
            min_speedup_name = r.name;
        }
    }

    double avg_speedup = total_speedup / results.size();

    printf("  Total benchmarks:     %zu\n", results.size());
    printf("  TLSF wins:            %d (%.1f%%)\n", tlsf_wins, 100.0 * tlsf_wins / results.size());
    printf("  Standard wins:        %d (%.1f%%)\n", std_wins, 100.0 * std_wins / results.size());
    printf("  Ties:                 %d (%.1f%%)\n", ties, 100.0 * ties / results.size());
    printf("\n");
    printf("  Average speedup:      %.2fx\n", avg_speedup);
    printf("  Best TLSF speedup:    %.2fx (%s)\n", max_speedup, max_speedup_name.c_str());
    printf("  Worst TLSF speedup:   %.2fx (%s)\n", min_speedup, min_speedup_name.c_str());

    print_throughput_table();
}

// ============================================================================
// Main
// ============================================================================

int main()
{
    printf("\n");
    printf("╔══════════════════════════════════════════════════════════════════════════════╗\n");
    printf("║          COMPREHENSIVE BENCHMARK: TLSF vs STANDARD ALLOCATION                ║\n");
    printf("║                                                                              ║\n");
    printf("║  Comparing performance across allocation patterns and STL containers         ║\n");
    printf("╚══════════════════════════════════════════════════════════════════════════════╝\n");

    print_header("RAW ALLOCATION BENCHMARKS");
    print_table_header();
    bench_small_allocations();
    bench_medium_allocations();
    bench_large_allocations();
    bench_mixed_sizes();
    bench_interleaved();
    print_table_footer();

    print_header("VECTOR BENCHMARKS");
    print_table_header();
    bench_vector_push_back();
    bench_vector_insert_middle();
    bench_vector_strings();
    print_table_footer();

    print_header("DEQUE BENCHMARKS");
    print_table_header();
    bench_deque_push();
    print_table_footer();

    print_header("MAP BENCHMARKS");
    print_table_header();
    bench_unordered_map_insert();
    bench_unordered_map_lookup();
    bench_map_ordered_insert();
    print_table_footer();

    print_header("LIST BENCHMARKS");
    print_table_header();
    bench_list_operations();
    print_table_footer();

    print_header("SET BENCHMARKS");
    print_table_header();
    bench_set_insert();
    print_table_footer();

    print_header("COMPLEX OBJECT BENCHMARKS");
    print_table_header();
    bench_complex_objects();
    print_table_footer();

    print_header("REAL-WORLD SIMULATION BENCHMARKS");
    print_table_header();
    bench_message_queue_simulation();
    bench_cache_simulation();
    print_table_footer();

    print_summary();

    printf("\n");
    return 0;
}
