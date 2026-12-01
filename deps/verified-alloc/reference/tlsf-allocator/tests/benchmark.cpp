#include <tlsf/allocator.hpp>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

using Clock = std::chrono::high_resolution_clock;

template <typename Func>
double benchmark(const char* name, int iterations, Func&& func)
{
    auto start = Clock::now();
    func();
    auto end = Clock::now();

    double ms = std::chrono::duration<double, std::milli>(end - start).count();
    double ops_per_sec = iterations / (ms / 1000.0);

    printf("%-25s %8d ops in %8.2f ms = %10.0f ops/sec\n",
           name, iterations, ms, ops_per_sec);

    return ms;
}

int main()
{
    printf("=== Allocator Benchmark ===\n\n");

    constexpr int ITERATIONS = 100000;
    constexpr size_t POOL_SIZE = 512 * 1024 * 1024; // 512MB

    std::vector<size_t> sizes;
    std::mt19937 rng(42);
    std::uniform_int_distribution<size_t> size_dist(16, 4096);

    for (int i = 0; i < ITERATIONS; ++i) {
        sizes.push_back(size_dist(rng));
    }

    // Benchmark 1: malloc/free
    {
        std::vector<void*> ptrs;
        ptrs.reserve(ITERATIONS);

        benchmark("malloc/free", ITERATIONS, [&]() {
            for (int i = 0; i < ITERATIONS; ++i) {
                ptrs.push_back(malloc(sizes[i]));
            }
            for (void* ptr : ptrs) {
                free(ptr);
            }
        });
    }

    // Benchmark 2: TLSF allocator
    {
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(ITERATIONS);

        benchmark("TLSF allocator", ITERATIONS, [&]() {
            for (int i = 0; i < ITERATIONS; ++i) {
                ptrs.push_back(alloc.allocate(sizes[i]));
            }
            for (void* ptr : ptrs) {
                alloc.deallocate(ptr);
            }
        });

        printf("  Peak usage: %zu bytes\n", alloc.get_stats().peak_usage);
    }

    // Benchmark 3: Pool allocator (fixed size)
    {
        tlsf::Pool<char[64], 1024> pool;
        std::vector<char(*)[64]> ptrs;
        ptrs.reserve(ITERATIONS);

        benchmark("Pool allocator (64B)", ITERATIONS, [&]() {
            for (int i = 0; i < ITERATIONS; ++i) {
                ptrs.push_back(pool.allocate());
            }
            for (auto* ptr : ptrs) {
                pool.deallocate(ptr);
            }
        });
    }

    // Benchmark 4: Interleaved alloc/free
    printf("\n--- Interleaved alloc/free pattern ---\n");

    {
        std::vector<void*> ptrs;
        ptrs.reserve(1000);

        benchmark("malloc interleaved", ITERATIONS, [&]() {
            for (int i = 0; i < ITERATIONS; ++i) {
                ptrs.push_back(malloc(sizes[i % sizes.size()]));
                if (ptrs.size() > 500) {
                    free(ptrs.back());
                    ptrs.pop_back();
                }
            }
            for (void* ptr : ptrs) {
                free(ptr);
            }
            ptrs.clear();
        });
    }

    {
        auto pool = std::make_unique<char[]>(POOL_SIZE);
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);
        std::vector<void*> ptrs;
        ptrs.reserve(1000);

        benchmark("TLSF interleaved", ITERATIONS, [&]() {
            for (int i = 0; i < ITERATIONS; ++i) {
                ptrs.push_back(alloc.allocate(sizes[i % sizes.size()]));
                if (ptrs.size() > 500) {
                    alloc.deallocate(ptrs.back());
                    ptrs.pop_back();
                }
            }
            for (void* ptr : ptrs) {
                alloc.deallocate(ptr);
            }
            ptrs.clear();
        });

        printf("  Final utilization: %.2f%%\n", alloc.get_utilization());
    }

    printf("\n=== Benchmark complete ===\n");
    return 0;
}
