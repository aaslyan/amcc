# TLSF Allocator Library

A high-performance C++17 header-only memory allocator library featuring:

- **TLSF (Two-Level Segregated Fit)** - O(1) allocation and deallocation
- **Pool Allocator** - Fast fixed-size object allocation
- **STL Integration** - Drop-in allocators for standard containers
- **Smart Pointers** - TLSF-backed `unique_ptr` with custom deleters

## Features

| Allocator | Time Complexity | Use Case |
|-----------|-----------------|----------|
| `tlsf::Allocator` | O(1) alloc/dealloc | General-purpose, real-time systems |
| `tlsf::Pool<T>` | O(1) alloc/dealloc | Fixed-size objects, high frequency |
| `tlsf::StdAllocator<T>` | O(1) | STL container backing |

## Quick Start

```cpp
#include <tlsf/allocator.hpp>

// Direct TLSF usage
char pool[1024 * 1024]; // 1MB pool
tlsf::Allocator alloc(pool, sizeof(pool));
void* ptr = alloc.allocate(256);
alloc.deallocate(ptr);

// STL containers with TLSF
tlsf::Vector<int> vec;
vec.push_back(42);

// Smart pointers
auto obj = tlsf::make_unique<MyClass>(args...);
```

## Installation

### CMake (FetchContent)

```cmake
include(FetchContent)
FetchContent_Declare(
    tlsf
    GIT_REPOSITORY https://github.com/yourname/tlsf-allocator.git
    GIT_TAG v1.0.0
)
FetchContent_MakeAvailable(tlsf)

target_link_libraries(your_target PRIVATE tlsf::tlsf)
```

### Manual

Copy the `include/tlsf` directory to your project and add to include path.

## Building

```bash
mkdir build && cd build
cmake ..
cmake --build .

# Run tests
ctest

# Run benchmark
./tests/benchmark
```

### Build Options

| Option | Default | Description |
|--------|---------|-------------|
| `TLSF_BUILD_TESTS` | ON | Build test suite |
| `TLSF_BUILD_EXAMPLES` | ON | Build examples |
| `TLSF_DEBUG` | OFF | Enable debug assertions |

## API Reference

### tlsf::Allocator

```cpp
// Create allocator with memory pool
tlsf::Allocator alloc(void* pool, size_t pool_size);

// Allocate memory
void* ptr = alloc.allocate(size_t size, size_t alignment = sizeof(void*));

// Deallocate memory
alloc.deallocate(void* ptr);

// Get statistics
const tlsf::AllocatorStats& stats = alloc.get_stats();
double utilization = alloc.get_utilization(); // percentage
```

### tlsf::Pool<T, PoolSize, BackingAllocator>

```cpp
// Create pool for type T
tlsf::Pool<MyObject, 64> pool; // 64 objects per block

// Allocate raw memory
T* ptr = pool.allocate();
pool.deallocate(ptr);

// Construct/destroy objects
T* obj = pool.construct(args...);
pool.destroy(obj);
```

### STL Containers

```cpp
tlsf::Vector<T>              // std::vector with TLSF
tlsf::Deque<T>               // std::deque with TLSF
tlsf::Queue<T>               // std::queue with TLSF
tlsf::UnorderedMap<K, V>     // std::unordered_map with TLSF
```

### Smart Pointers

```cpp
// Single object
auto ptr = tlsf::make_unique<T>(args...);

// Array
auto arr = tlsf::make_unique_array<T>(count);
```

### Global Allocator Configuration

Configure pool size before including headers:

```cpp
#define TLSF_DEFAULT_POOL_SIZE (128 * 1024 * 1024) // 128MB
#include <tlsf/allocator.hpp>
```

Or use template parameter:

```cpp
using MyAllocator = tlsf::GlobalAllocator<256 * 1024 * 1024>; // 256MB
```

## Thread Safety

- `tlsf::Allocator` is **NOT thread-safe**. Use one instance per thread.
- `tlsf::GlobalAllocator` uses **thread-local storage** - each thread gets its own allocator.
- `tlsf::Pool` is **NOT thread-safe**. Use one instance per thread.

For multi-threaded applications, either:
1. Use `tlsf::GlobalAllocator` (thread-local singletons)
2. Create per-thread `tlsf::Allocator` instances
3. Add external synchronization

## Performance

Typical benchmark results (1M operations, mixed sizes 16-4096 bytes):

| Allocator | Throughput |
|-----------|------------|
| malloc/free | ~2M ops/sec |
| TLSF | ~5M ops/sec |
| Pool (fixed size) | ~20M ops/sec |

## License

MIT License - See LICENSE file for details.

## Credits

Based on the TLSF algorithm by Matthew Conte.
