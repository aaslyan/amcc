// Pool Allocator - Fixed-size object pool with configurable backing allocator
// Part of the TLSF Allocator Library

#pragma once

#include "debug.hpp"
#include "../../alloc.h"

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <stdexcept>
#include <utility>
#include <new>
#include <type_traits>

namespace tlsf {

// Default system allocator using std::aligned_alloc
struct SystemAllocator {
    void* allocate(std::size_t size, std::size_t alignment)
    {
        // aligned_alloc wants a size that is a multiple of the alignment
        const std::size_t rounded = (size + alignment - 1) / alignment * alignment;
        void* ptr = std::aligned_alloc(alignment, rounded);
        if (!ptr) throw std::bad_alloc();
        return ptr;
    }

    void deallocate(void* ptr, std::size_t, std::size_t)
    {
        std::free(ptr);
    }
};

// Memory pool allocator for objects of type T, over alloc.h's pool_t.
// Chunks of PoolSize rows come from BackingAllocator::allocate/deallocate.
template <typename T, std::size_t PoolSize = 64, typename BackingAllocator = SystemAllocator>
class Pool {
public:
    Pool()
        : m_allocator()
    {
        init();
    }

    Pool(BackingAllocator&& alloc)
        : m_allocator(std::move(alloc))
    {
        init();
    }

    // As in the basis: the copy is an empty pool with a copy of the allocator.
    Pool(const Pool& other)
        : m_allocator(other.m_allocator)
    {
        init();
    }

    Pool& operator=(const Pool&) = delete;

    // Allocate a single slot for a T object
    T* allocate()
    {
        void* row = pool_alloc(&m_pool);
        if (row == nullptr) {
            throw std::bad_alloc();
        }
        return static_cast<T*>(row);
    }

    // Return a slot to the free list
    void deallocate(T* t)
    {
        pool_free(&m_pool, static_cast<void*>(t));
    }

    // Allocate and construct a T object
    template <typename... Args>
    T* construct(Args&&... args)
    {
        T* ret = allocate();
        new (ret) T(std::forward<Args>(args)...);
        return ret;
    }

    // Destroy a T object and return its slot
    void destroy(T* t)
    {
        t->~T();
        deallocate(t);
    }

    ~Pool()
    {
        pool_destroy(&m_pool);
    }

private:
    void init()
    {
        chunk_source src;
        src.alloc = &Pool::source_alloc;
        src.free = &Pool::source_free;
        src.ctx = this;
        if (pool_init(&m_pool, src, sizeof(T), alignof(T), PoolSize) == 0u) {
            throw std::invalid_argument("Invalid pool parameters");
        }
    }

    static void* source_alloc(void* ctx, std::size_t bytes, std::size_t align)
    {
        return static_cast<Pool*>(ctx)->m_allocator.allocate(bytes, align);
    }

    static void source_free(void* ctx, void* p)
    {
        Pool* self = static_cast<Pool*>(ctx);
        self->m_allocator.deallocate(p, pool_chunk_bytes(&self->m_pool), self->m_pool.row_align);
    }

    pool_t m_pool;
    BackingAllocator m_allocator;
};

// STL-compatible allocator wrapper for Pool
template <typename T, std::size_t PoolSize = 64, typename BackingAllocator = SystemAllocator>
class PoolAllocator {
public:
    using value_type = T;
    using pointer = T*;
    using const_pointer = const T*;
    using size_type = std::size_t;
    using difference_type = std::ptrdiff_t;
    using propagate_on_container_copy_assignment = std::true_type;
    using propagate_on_container_move_assignment = std::true_type;
    using propagate_on_container_swap = std::true_type;

    template <typename U>
    struct rebind {
        using other = PoolAllocator<U, PoolSize, BackingAllocator>;
    };

    PoolAllocator() = default;

    template <typename U>
    PoolAllocator(const PoolAllocator<U, PoolSize, BackingAllocator>&) noexcept {}

    pointer allocate(size_type n)
    {
        pointer result = nullptr;
        if (n == 0) {
            // result stays nullptr
        } else if (n > 1) {
            throw std::bad_alloc();
        } else {
            result = pool_.allocate();
        }
        return result;
    }

    void deallocate(pointer p, size_type n) noexcept
    {
        if (p && n == 1) pool_.deallocate(p);
    }

    template <typename U, typename... Args>
    void construct(U* p, Args&&... args)
    {
        ::new (static_cast<void*>(p)) U(std::forward<Args>(args)...);
    }

    template <typename U>
    void destroy(U* p) noexcept { p->~U(); }

    bool operator==(const PoolAllocator&) const noexcept { return true; }
    bool operator!=(const PoolAllocator&) const noexcept { return false; }

private:
    Pool<T, PoolSize, BackingAllocator> pool_;
};

} // namespace tlsf
