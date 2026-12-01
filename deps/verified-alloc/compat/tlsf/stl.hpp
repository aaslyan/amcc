// STL Integration for TLSF Allocator
// Provides STL-compatible allocators, smart pointers, and container aliases

#pragma once

#include "tlsf.hpp"
#include <deque>
#include <memory>
#include <queue>
#include <type_traits>
#include <unordered_map>
#include <vector>

namespace tlsf {

// Configurable default pool size (can be overridden before including this header)
#ifndef TLSF_DEFAULT_POOL_SIZE
#define TLSF_DEFAULT_POOL_SIZE (64 * 1024 * 1024) // 64MB default
#endif

// Thread-local TLSF allocator singleton
// Pool size is configurable via template parameter
template <std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
class GlobalAllocator {
public:
    static Allocator& instance()
    {
        // State is over-aligned (Allocator is alignas(64)) and some platforms
        // (macOS) do not honour that for thread-local storage, so the
        // thread-local is a small owner and State lives on the aligned heap.
        thread_local Holder holder;
        return holder.state->alloc;
    }

    static const AllocatorStats& get_stats() { return instance().get_stats(); }
    static double get_utilization() { return instance().get_utilization(); }

private:
    struct State {
        std::unique_ptr<char[]> memory;
        Allocator alloc;
        State()
            : memory(std::make_unique<char[]>(PoolSize))
            , alloc(memory.get(), PoolSize)
        {
        }
    };

    struct Holder {
        std::unique_ptr<State> state;
        Holder()
            : state(new State())
        {
        }
    };

    GlobalAllocator() = default;
};

// Default global allocator type alias
using DefaultGlobalAllocator = GlobalAllocator<TLSF_DEFAULT_POOL_SIZE>;

// Wrapper that delegates to a GlobalAllocator singleton
// Can be copied/moved freely since it just references the singleton
template <std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
struct SharedAllocator {
    void* allocate(std::size_t size, std::size_t alignment = sizeof(void*))
    {
        return GlobalAllocator<PoolSize>::instance().allocate(size, alignment);
    }

    void deallocate(void* ptr, std::size_t size = 0, std::size_t alignment = sizeof(void*))
    {
        GlobalAllocator<PoolSize>::instance().deallocate(ptr, size, alignment);
    }

    const AllocatorStats& get_stats() const { return GlobalAllocator<PoolSize>::get_stats(); }
    double get_utilization() const { return GlobalAllocator<PoolSize>::get_utilization(); }
};

// Custom deleter for unique_ptr using TLSF
template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
struct Deleter {
    void operator()(T* ptr) const noexcept
    {
        if (ptr) {
            ptr->~T();
            GlobalAllocator<PoolSize>::instance().deallocate(ptr, sizeof(T), alignof(T));
        }
    }
};

// Custom deleter for array unique_ptr using TLSF
template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
struct ArrayDeleter {
    std::size_t count = 0;

    void operator()(T* ptr) const noexcept
    {
        if (ptr) {
            if constexpr (!std::is_trivially_destructible<T>::value) {
                for (std::size_t i = 0; i < count; ++i) {
                    ptr[i].~T();
                }
            }
            GlobalAllocator<PoolSize>::instance().deallocate(ptr, sizeof(T) * count, alignof(T));
        }
    }
};

// STL-compatible allocator that routes to GlobalAllocator
template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
class StdAllocator {
public:
    using value_type = T;

    StdAllocator() noexcept = default;

    template <typename U>
    StdAllocator(const StdAllocator<U, PoolSize>&) noexcept {}

    T* allocate(std::size_t n)
    {
        T* result = nullptr;
        if (n > 0) {
            void* mem = GlobalAllocator<PoolSize>::instance().allocate(n * sizeof(T), alignof(T));
            result = static_cast<T*>(mem);
        }
        return result;
    }

    void deallocate(T* ptr, std::size_t n) noexcept
    {
        if (ptr && n > 0) {
            GlobalAllocator<PoolSize>::instance().deallocate(ptr, n * sizeof(T), alignof(T));
        }
    }

    template <typename U>
    struct rebind {
        using other = StdAllocator<U, PoolSize>;
    };

    bool operator==(const StdAllocator&) const noexcept { return true; }
    bool operator!=(const StdAllocator&) const noexcept { return false; }
};

// Smart pointer aliases
template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
using UniquePtr = std::unique_ptr<T, Deleter<T, PoolSize>>;

template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
using UniqueArrayPtr = std::unique_ptr<T, ArrayDeleter<T, PoolSize>>;

// Factory functions for smart pointers
template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE, typename... Args>
inline UniquePtr<T, PoolSize> make_unique(Args&&... args)
{
    void* mem = GlobalAllocator<PoolSize>::instance().allocate(sizeof(T), alignof(T));
    try {
        T* obj = new (mem) T(std::forward<Args>(args)...);
        return UniquePtr<T, PoolSize>(obj);
    } catch (...) {
        GlobalAllocator<PoolSize>::instance().deallocate(mem, sizeof(T), alignof(T));
        throw;
    }
}

template <typename T, std::size_t PoolSize = TLSF_DEFAULT_POOL_SIZE>
inline UniqueArrayPtr<T, PoolSize> make_unique_array(std::size_t count)
{
    UniqueArrayPtr<T, PoolSize> result(nullptr, ArrayDeleter<T, PoolSize>{0});
    if (count > 0) {
        void* mem = GlobalAllocator<PoolSize>::instance().allocate(sizeof(T) * count, alignof(T));
        T* ptr = static_cast<T*>(mem);
        if constexpr (!std::is_trivially_default_constructible<T>::value) {
            for (std::size_t i = 0; i < count; ++i) {
                new (&ptr[i]) T();
            }
        }
        result = UniqueArrayPtr<T, PoolSize>(ptr, ArrayDeleter<T, PoolSize>{count});
    }
    return result;
}

// Container aliases using default pool size
template <typename T>
using Vector = std::vector<T, StdAllocator<T>>;

template <typename T>
using Deque = std::deque<T, StdAllocator<T>>;

template <typename T>
using Queue = std::queue<T, Deque<T>>;

template <typename K, typename V, typename Hash = std::hash<K>, typename Eq = std::equal_to<K>>
using UnorderedMap = std::unordered_map<K, V, Hash, Eq, StdAllocator<std::pair<const K, V>>>;

} // namespace tlsf
