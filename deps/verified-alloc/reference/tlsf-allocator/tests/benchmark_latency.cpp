// Latency Benchmark - Shows TLSF's deterministic timing advantage
// Measures worst-case and percentile latencies, not just throughput

#include <tlsf/allocator.hpp>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>

using Clock = std::chrono::high_resolution_clock;
using Nano = std::chrono::nanoseconds;

struct LatencyStats {
    double min_ns;
    double max_ns;
    double avg_ns;
    double p50_ns;
    double p95_ns;
    double p99_ns;
    double p999_ns;
    double stddev_ns;
};

LatencyStats calculate_stats(std::vector<int64_t>& latencies)
{
    std::sort(latencies.begin(), latencies.end());

    size_t n = latencies.size();
    double sum = std::accumulate(latencies.begin(), latencies.end(), 0.0);
    double avg = sum / n;

    double sq_sum = 0;
    for (auto l : latencies) {
        sq_sum += (l - avg) * (l - avg);
    }
    double stddev = std::sqrt(sq_sum / n);

    return {
        .min_ns = (double)latencies[0],
        .max_ns = (double)latencies[n - 1],
        .avg_ns = avg,
        .p50_ns = (double)latencies[n / 2],
        .p95_ns = (double)latencies[(size_t)(n * 0.95)],
        .p99_ns = (double)latencies[(size_t)(n * 0.99)],
        .p999_ns = (double)latencies[(size_t)(n * 0.999)],
        .stddev_ns = stddev
    };
}

void print_stats_row(const char* name, const LatencyStats& s)
{
    printf("│ %-12s │ %8.0f │ %8.0f │ %8.0f │ %8.0f │ %8.0f │ %8.0f │ %8.0f │\n",
           name, s.min_ns, s.avg_ns, s.p50_ns, s.p95_ns, s.p99_ns, s.p999_ns, s.max_ns);
}

void benchmark_allocation_latency(size_t alloc_size, int iterations)
{
    printf("\n┌─────────────────────────────────────────────────────────────────────────────────┐\n");
    printf("│ Allocation Latency: %zu bytes, %d iterations %*s│\n",
           alloc_size, iterations, (int)(35 - std::to_string(alloc_size).length() - std::to_string(iterations).length()), "");
    printf("├──────────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┤\n");
    printf("│ Allocator    │  Min(ns) │  Avg(ns) │  P50(ns) │  P95(ns) │  P99(ns) │ P999(ns) │  Max(ns) │\n");
    printf("├──────────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┤\n");

    // Standard malloc
    {
        std::vector<int64_t> latencies;
        latencies.reserve(iterations);
        std::vector<void*> ptrs;
        ptrs.reserve(iterations);

        for (int i = 0; i < iterations; ++i) {
            auto start = Clock::now();
            void* ptr = malloc(alloc_size);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            ptrs.push_back(ptr);
        }

        for (void* p : ptrs) free(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("malloc", stats);
    }

    // TLSF (pre-initialized)
    {
        constexpr size_t POOL_SIZE = 512 * 1024 * 1024;
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);

        std::vector<int64_t> latencies;
        latencies.reserve(iterations);
        std::vector<void*> ptrs;
        ptrs.reserve(iterations);

        for (int i = 0; i < iterations; ++i) {
            auto start = Clock::now();
            void* ptr = alloc.allocate(alloc_size);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            ptrs.push_back(ptr);
        }

        for (void* p : ptrs) alloc.deallocate(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("TLSF", stats);
    }

    printf("└──────────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┘\n");
}

void benchmark_mixed_latency()
{
    constexpr int ITERATIONS = 100000;
    std::mt19937 rng(42);

    std::vector<size_t> sizes;
    for (int i = 0; i < ITERATIONS; ++i) {
        // Mix of sizes: 70% small, 20% medium, 10% large
        int r = rng() % 100;
        if (r < 70) sizes.push_back(32 + (rng() % 96));        // 32-128 bytes
        else if (r < 90) sizes.push_back(256 + (rng() % 768)); // 256-1024 bytes
        else sizes.push_back(2048 + (rng() % 14336));          // 2KB-16KB
    }

    printf("\n┌─────────────────────────────────────────────────────────────────────────────────┐\n");
    printf("│ Mixed Size Allocation Latency (32B-16KB, %d iterations) %*s│\n",
           ITERATIONS, 20, "");
    printf("├──────────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┤\n");
    printf("│ Allocator    │  Min(ns) │  Avg(ns) │  P50(ns) │  P95(ns) │  P99(ns) │ P999(ns) │  Max(ns) │\n");
    printf("├──────────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┤\n");

    // Standard malloc
    {
        std::vector<int64_t> latencies;
        latencies.reserve(ITERATIONS);
        std::vector<void*> ptrs;
        ptrs.reserve(ITERATIONS);

        for (int i = 0; i < ITERATIONS; ++i) {
            auto start = Clock::now();
            void* ptr = malloc(sizes[i]);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            ptrs.push_back(ptr);
        }

        for (void* p : ptrs) free(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("malloc", stats);
    }

    // TLSF
    {
        constexpr size_t POOL_SIZE = 512 * 1024 * 1024;
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);

        std::vector<int64_t> latencies;
        latencies.reserve(ITERATIONS);
        std::vector<void*> ptrs;
        ptrs.reserve(ITERATIONS);

        for (int i = 0; i < ITERATIONS; ++i) {
            auto start = Clock::now();
            void* ptr = alloc.allocate(sizes[i]);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            ptrs.push_back(ptr);
        }

        for (void* p : ptrs) alloc.deallocate(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("TLSF", stats);
    }

    printf("└──────────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┘\n");
}

void benchmark_under_pressure()
{
    // Simulate fragmented heap - allocate/free randomly, then measure latency
    constexpr int SETUP_OPS = 50000;
    constexpr int MEASURE_OPS = 10000;

    printf("\n┌─────────────────────────────────────────────────────────────────────────────────┐\n");
    printf("│ Latency Under Memory Pressure (after 50K random alloc/free ops)                │\n");
    printf("├──────────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┤\n");
    printf("│ Allocator    │  Min(ns) │  Avg(ns) │  P50(ns) │  P95(ns) │  P99(ns) │ P999(ns) │  Max(ns) │\n");
    printf("├──────────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┤\n");

    std::mt19937 rng(123);

    // Standard malloc under pressure
    {
        std::vector<void*> live_ptrs;

        // Create fragmentation
        for (int i = 0; i < SETUP_OPS; ++i) {
            if (live_ptrs.empty() || (rng() % 2 == 0 && live_ptrs.size() < 10000)) {
                live_ptrs.push_back(malloc(64 + (rng() % 2048)));
            } else {
                size_t idx = rng() % live_ptrs.size();
                free(live_ptrs[idx]);
                live_ptrs.erase(live_ptrs.begin() + idx);
            }
        }

        // Measure latency
        std::vector<int64_t> latencies;
        latencies.reserve(MEASURE_OPS);
        std::vector<void*> measured_ptrs;
        measured_ptrs.reserve(MEASURE_OPS);

        for (int i = 0; i < MEASURE_OPS; ++i) {
            size_t size = 64 + (rng() % 2048);
            auto start = Clock::now();
            void* ptr = malloc(size);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            measured_ptrs.push_back(ptr);
        }

        for (void* p : live_ptrs) free(p);
        for (void* p : measured_ptrs) free(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("malloc", stats);
    }

    // TLSF under pressure
    {
        constexpr size_t POOL_SIZE = 256 * 1024 * 1024;
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);

        std::vector<void*> live_ptrs;
        std::mt19937 rng2(123); // Same seed for fair comparison

        // Create fragmentation
        for (int i = 0; i < SETUP_OPS; ++i) {
            if (live_ptrs.empty() || (rng2() % 2 == 0 && live_ptrs.size() < 10000)) {
                try {
                    live_ptrs.push_back(alloc.allocate(64 + (rng2() % 2048)));
                } catch (...) {}
            } else {
                size_t idx = rng2() % live_ptrs.size();
                alloc.deallocate(live_ptrs[idx]);
                live_ptrs.erase(live_ptrs.begin() + idx);
            }
        }

        // Measure latency
        std::vector<int64_t> latencies;
        latencies.reserve(MEASURE_OPS);
        std::vector<void*> measured_ptrs;
        measured_ptrs.reserve(MEASURE_OPS);

        for (int i = 0; i < MEASURE_OPS; ++i) {
            size_t size = 64 + (rng2() % 2048);
            auto start = Clock::now();
            void* ptr = alloc.allocate(size);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
            measured_ptrs.push_back(ptr);
        }

        for (void* p : live_ptrs) alloc.deallocate(p);
        for (void* p : measured_ptrs) alloc.deallocate(p);

        auto stats = calculate_stats(latencies);
        print_stats_row("TLSF", stats);
    }

    printf("└──────────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┘\n");
}

void benchmark_deallocation_latency()
{
    constexpr int ITERATIONS = 50000;

    printf("\n┌─────────────────────────────────────────────────────────────────────────────────┐\n");
    printf("│ Deallocation Latency (1KB blocks, %d iterations) %*s│\n",
           ITERATIONS, 26, "");
    printf("├──────────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┬──────────┤\n");
    printf("│ Allocator    │  Min(ns) │  Avg(ns) │  P50(ns) │  P95(ns) │  P99(ns) │ P999(ns) │  Max(ns) │\n");
    printf("├──────────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┼──────────┤\n");

    // Standard free
    {
        std::vector<void*> ptrs;
        for (int i = 0; i < ITERATIONS; ++i) {
            ptrs.push_back(malloc(1024));
        }

        std::vector<int64_t> latencies;
        latencies.reserve(ITERATIONS);

        for (void* p : ptrs) {
            auto start = Clock::now();
            free(p);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
        }

        auto stats = calculate_stats(latencies);
        print_stats_row("free", stats);
    }

    // TLSF deallocate
    {
        constexpr size_t POOL_SIZE = 256 * 1024 * 1024;
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);

        std::vector<void*> ptrs;
        for (int i = 0; i < ITERATIONS; ++i) {
            ptrs.push_back(alloc.allocate(1024));
        }

        std::vector<int64_t> latencies;
        latencies.reserve(ITERATIONS);

        for (void* p : ptrs) {
            auto start = Clock::now();
            alloc.deallocate(p);
            auto end = Clock::now();
            latencies.push_back(std::chrono::duration_cast<Nano>(end - start).count());
        }

        auto stats = calculate_stats(latencies);
        print_stats_row("TLSF", stats);
    }

    printf("└──────────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┴──────────┘\n");
}

int main()
{
    printf("\n");
    printf("╔══════════════════════════════════════════════════════════════════════════════════╗\n");
    printf("║                    LATENCY BENCHMARK: TLSF vs malloc                             ║\n");
    printf("║                                                                                  ║\n");
    printf("║  Measuring allocation latency percentiles (P50, P95, P99, P99.9)                 ║\n");
    printf("║  TLSF advantage: bounded worst-case latency (O(1) guaranteed)                    ║\n");
    printf("╚══════════════════════════════════════════════════════════════════════════════════╝\n");

    // Different allocation sizes
    benchmark_allocation_latency(64, 50000);      // Small
    benchmark_allocation_latency(1024, 50000);    // Medium
    benchmark_allocation_latency(8192, 20000);    // Large

    // Mixed sizes
    benchmark_mixed_latency();

    // Under memory pressure (fragmented heap)
    benchmark_under_pressure();

    // Deallocation latency
    benchmark_deallocation_latency();

    printf("\n");
    printf("╔══════════════════════════════════════════════════════════════════════════════════╗\n");
    printf("║  KEY INSIGHT: Compare Max latency and P99.9 - TLSF has tighter bounds            ║\n");
    printf("║                                                                                  ║\n");
    printf("║  malloc may have lower average latency, but occasional spikes (coalescing,       ║\n");
    printf("║  mmap syscalls, lock contention) cause high tail latency.                        ║\n");
    printf("║                                                                                  ║\n");
    printf("║  TLSF guarantees O(1) worst-case - critical for real-time systems.               ║\n");
    printf("╚══════════════════════════════════════════════════════════════════════════════════╝\n\n");

    return 0;
}
