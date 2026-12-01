// Pool Allocator Benchmark - Compares Pool vs malloc/free for fixed-size objects

#include <tlsf/pool.hpp>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
#include <algorithm>
#include <numeric>
#include <new>

using Clock = std::chrono::high_resolution_clock;
using Duration = std::chrono::duration<double, std::milli>;
using Nano = std::chrono::nanoseconds;

template <typename Func>
double measure(Func&& func, int warmup = 2, int runs = 5)
{
    for (int i = 0; i < warmup; ++i) func();
    double total = 0;
    for (int i = 0; i < runs; ++i) {
        auto start = Clock::now();
        func();
        auto end = Clock::now();
        total += Duration(end - start).count();
    }
    return total / runs;
}

struct LatencyStats {
    double min_ns, avg_ns, p50_ns, p95_ns, p99_ns, p999_ns, max_ns;
};

LatencyStats calc_stats(std::vector<int64_t>& lat)
{
    std::sort(lat.begin(), lat.end());
    size_t n = lat.size();
    double sum = std::accumulate(lat.begin(), lat.end(), 0.0);
    return {
        static_cast<double>(lat[0]),
        sum / n,
        static_cast<double>(lat[n / 2]),
        static_cast<double>(lat[static_cast<size_t>(n * 0.95)]),
        static_cast<double>(lat[static_cast<size_t>(n * 0.99)]),
        static_cast<double>(lat[static_cast<size_t>(n * 0.999)]),
        static_cast<double>(lat[n - 1])
    };
}

// ============================================================================
// Throughput benchmarks
// ============================================================================

template <typename T, int PoolSize>
void bench_throughput(const char* label, int N)
{
    double malloc_ms = measure([&]() {
        std::vector<T*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(static_cast<T*>(std::malloc(sizeof(T))));
        }
        for (T* p : ptrs) std::free(p);
    });

    double new_ms = measure([&]() {
        std::vector<T*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(new T());
        }
        for (T* p : ptrs) delete p;
    });

    tlsf::Pool<T, PoolSize> pool;
    double pool_ms = measure([&]() {
        std::vector<T*> ptrs;
        ptrs.reserve(N);
        for (int i = 0; i < N; ++i) {
            ptrs.push_back(pool.allocate());
        }
        for (T* p : ptrs) pool.deallocate(p);
    });

    double malloc_ops = N / (malloc_ms / 1000.0);
    double new_ops = N / (new_ms / 1000.0);
    double pool_ops = N / (pool_ms / 1000.0);
    double vs_malloc = malloc_ms / pool_ms;
    double vs_new = new_ms / pool_ms;

    printf("  %-36s %10.2f ms  %10.2f ms  %10.2f ms  %6.2fx  %6.2fx\n",
           label, malloc_ms, new_ms, pool_ms, vs_malloc, vs_new);
}

void bench_interleaved(const char* label, int N, int max_live)
{
    std::mt19937 rng(42);

    double malloc_ms = measure([&]() {
        std::vector<void*> ptrs;
        ptrs.reserve(max_live);
        std::mt19937 r(42);
        for (int i = 0; i < N; ++i) {
            if (ptrs.empty() || (r() % 2 == 0 && static_cast<int>(ptrs.size()) < max_live)) {
                ptrs.push_back(std::malloc(64));
            } else {
                size_t idx = r() % ptrs.size();
                std::free(ptrs[idx]);
                ptrs[idx] = ptrs.back();
                ptrs.pop_back();
            }
        }
        for (void* p : ptrs) std::free(p);
    });

    double new_ms = measure([&]() {
        struct Obj { char data[64]; };
        std::vector<Obj*> ptrs;
        ptrs.reserve(max_live);
        std::mt19937 r(42);
        for (int i = 0; i < N; ++i) {
            if (ptrs.empty() || (r() % 2 == 0 && static_cast<int>(ptrs.size()) < max_live)) {
                ptrs.push_back(new Obj());
            } else {
                size_t idx = r() % ptrs.size();
                delete ptrs[idx];
                ptrs[idx] = ptrs.back();
                ptrs.pop_back();
            }
        }
        for (Obj* p : ptrs) delete p;
    });

    struct Obj { char data[64]; };
    double pool_ms = measure([&]() {
        tlsf::Pool<Obj, 256> pool;
        std::vector<Obj*> ptrs;
        ptrs.reserve(max_live);
        std::mt19937 r(42);
        for (int i = 0; i < N; ++i) {
            if (ptrs.empty() || (r() % 2 == 0 && static_cast<int>(ptrs.size()) < max_live)) {
                ptrs.push_back(pool.allocate());
            } else {
                size_t idx = r() % ptrs.size();
                pool.deallocate(ptrs[idx]);
                ptrs[idx] = ptrs.back();
                ptrs.pop_back();
            }
        }
        for (Obj* p : ptrs) pool.deallocate(p);
    });

    double vs_malloc = malloc_ms / pool_ms;
    double vs_new = new_ms / pool_ms;
    printf("  %-36s %10.2f ms  %10.2f ms  %10.2f ms  %6.2fx  %6.2fx\n",
           label, malloc_ms, new_ms, pool_ms, vs_malloc, vs_new);
}

// ============================================================================
// Latency benchmarks
// ============================================================================

void bench_latency(const char* label, size_t obj_size, int iterations)
{
    printf("\n  %s (%zu bytes, %d iterations)\n", label, obj_size, iterations);
    printf("  %-10s %8s %8s %8s %8s %8s %8s %8s\n",
           "", "Min", "Avg", "P50", "P95", "P99", "P99.9", "Max");

    // malloc
    {
        std::vector<int64_t> lat;
        lat.reserve(iterations);
        std::vector<void*> ptrs;
        ptrs.reserve(iterations);
        for (int i = 0; i < iterations; ++i) {
            auto s = Clock::now();
            void* p = std::malloc(obj_size);
            auto e = Clock::now();
            lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            ptrs.push_back(p);
        }
        for (void* p : ptrs) std::free(p);
        auto st = calc_stats(lat);
        printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
               "malloc", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
    }

    // new/delete
    {
        std::vector<int64_t> lat;
        lat.reserve(iterations);
        std::vector<void*> ptrs;
        ptrs.reserve(iterations);
        for (int i = 0; i < iterations; ++i) {
            auto s = Clock::now();
            void* p = ::operator new(obj_size);
            auto e = Clock::now();
            lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            ptrs.push_back(p);
        }
        for (void* p : ptrs) ::operator delete(p);
        auto st = calc_stats(lat);
        printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
               "new", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
    }

    // Pool - need to use a char array of the right size
    {
        struct Obj { char data[1]; }; // placeholder, we'll use a lambda with the real size
        // Use a pool of chars with appropriate size
        // Actually we need a concrete type. Let's template on a few sizes.
    }
}

template <size_t ObjSize>
void bench_pool_latency(const char* label, int iterations)
{
    struct Obj { char data[ObjSize]; };

    printf("\n  %s (%zu bytes, %d iterations)\n", label, ObjSize, iterations);
    printf("  %-10s %8s %8s %8s %8s %8s %8s %8s\n",
           "", "Min", "Avg", "P50", "P95", "P99", "P99.9", "Max");

    // malloc
    {
        std::vector<int64_t> lat;
        lat.reserve(iterations);
        std::vector<void*> ptrs;
        ptrs.reserve(iterations);
        for (int i = 0; i < iterations; ++i) {
            auto s = Clock::now();
            void* p = std::malloc(ObjSize);
            auto e = Clock::now();
            lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            ptrs.push_back(p);
        }
        for (void* p : ptrs) std::free(p);
        auto st = calc_stats(lat);
        printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
               "malloc", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
    }

    // new
    {
        std::vector<int64_t> lat;
        lat.reserve(iterations);
        std::vector<Obj*> ptrs;
        ptrs.reserve(iterations);
        for (int i = 0; i < iterations; ++i) {
            auto s = Clock::now();
            Obj* p = new Obj();
            auto e = Clock::now();
            lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            ptrs.push_back(p);
        }
        for (Obj* p : ptrs) delete p;
        auto st = calc_stats(lat);
        printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
               "new", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
    }

    // Pool
    {
        tlsf::Pool<Obj, 256> pool;
        std::vector<int64_t> lat;
        lat.reserve(iterations);
        std::vector<Obj*> ptrs;
        ptrs.reserve(iterations);
        for (int i = 0; i < iterations; ++i) {
            auto s = Clock::now();
            Obj* p = pool.allocate();
            auto e = Clock::now();
            lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            ptrs.push_back(p);
        }
        for (Obj* p : ptrs) pool.deallocate(p);
        auto st = calc_stats(lat);
        printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
               "Pool", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
    }
}

// ============================================================================
// Main
// ============================================================================

int main()
{
    printf("\n");
    printf("======================================================================\n");
    printf("  POOL ALLOCATOR BENCHMARK: Pool vs malloc/free vs new/delete\n");
    printf("======================================================================\n");

    // --- Throughput ---
    printf("\n-- Throughput: Sequential alloc-all then free-all ----------------------\n");
    printf("  %-36s %12s  %12s  %12s  %8s  %8s\n",
           "Scenario", "malloc/free", "new/delete", "Pool", "Pool/mal", "Pool/new");
    printf("  ------------------------------------"
           " ------------  ------------  ------------  --------  --------\n");

    struct Small { char data[16]; };
    struct Med { char data[64]; };
    struct Big { char data[256]; };
    struct Large { char data[1024]; };
    struct XL { char data[4096]; };

    bench_throughput<Small, 256>("16B objects x 100K", 100000);
    bench_throughput<Med, 256>("64B objects x 100K", 100000);
    bench_throughput<Big, 256>("256B objects x 100K", 100000);
    bench_throughput<Large, 128>("1KB objects x 50K", 50000);
    bench_throughput<XL, 64>("4KB objects x 20K", 20000);

    printf("\n-- Throughput: Interleaved alloc/free ----------------------------------\n");
    printf("  %-36s %12s  %12s  %12s  %8s  %8s\n",
           "Scenario", "malloc/free", "new/delete", "Pool", "Pool/mal", "Pool/new");
    printf("  ------------------------------------"
           " ------------  ------------  ------------  --------  --------\n");

    bench_interleaved("64B interleaved 100K ops", 100000, 500);
    bench_interleaved("64B interleaved 500K ops", 500000, 2000);
    bench_interleaved("64B interleaved 1M ops", 1000000, 5000);

    // --- Latency ---
    printf("\n-- Allocation Latency -------------------------------------------------\n");

    bench_pool_latency<16>("Small objects", 50000);
    bench_pool_latency<64>("Medium objects", 50000);
    bench_pool_latency<256>("Large objects", 50000);
    bench_pool_latency<1024>("1KB objects", 50000);
    bench_pool_latency<4096>("4KB objects", 20000);

    // --- Deallocation latency ---
    printf("\n-- Deallocation Latency -----------------------------------------------\n");

    auto bench_dealloc = [](const char* label, size_t obj_size, int iterations) {
        printf("\n  %s (%zu bytes, %d iterations)\n", label, obj_size, iterations);
        printf("  %-10s %8s %8s %8s %8s %8s %8s %8s\n",
               "", "Min", "Avg", "P50", "P95", "P99", "P99.9", "Max");

        // free
        {
            std::vector<void*> ptrs;
            for (int i = 0; i < iterations; ++i)
                ptrs.push_back(std::malloc(obj_size));
            std::vector<int64_t> lat;
            lat.reserve(iterations);
            for (void* p : ptrs) {
                auto s = Clock::now();
                std::free(p);
                auto e = Clock::now();
                lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            }
            auto st = calc_stats(lat);
            printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
                   "free", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
        }

        // delete
        {
            std::vector<void*> ptrs;
            for (int i = 0; i < iterations; ++i)
                ptrs.push_back(::operator new(obj_size));
            std::vector<int64_t> lat;
            lat.reserve(iterations);
            for (void* p : ptrs) {
                auto s = Clock::now();
                ::operator delete(p);
                auto e = Clock::now();
                lat.push_back(std::chrono::duration_cast<Nano>(e - s).count());
            }
            auto st = calc_stats(lat);
            printf("  %-10s %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns %7.0fns\n",
                   "delete", st.min_ns, st.avg_ns, st.p50_ns, st.p95_ns, st.p99_ns, st.p999_ns, st.max_ns);
        }
    };

    bench_dealloc("Deallocation", 64, 50000);

    printf("\n======================================================================\n\n");
    return 0;
}
