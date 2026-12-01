// Pool Allocator - Fixed-size object pool with configurable backing allocator
// Part of the TLSF Allocator Library

#pragma once

#include "debug.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <new>
#include <type_traits>

namespace tlsf {

// Default system allocator using std::aligned_alloc
struct SystemAllocator {
    void* allocate(std::size_t size, std::size_t alignment)
    {
        void* ptr = std::aligned_alloc(alignment, size);
        if (!ptr) throw std::bad_alloc();
        return ptr;
    }

    void deallocate(void* ptr, std::size_t, std::size_t)
    {
        std::free(ptr);
    }
};

// Memory pool allocator for objects of type T
// Supports a custom global allocator for memory management
template <typename T, std::size_t PoolSize = 64, typename BackingAllocator = SystemAllocator>
class Pool {
public:
    Pool()
        : free_(nullptr)
        , block_(nullptr)
        , first_slot_(nullptr)
        , tsize_(calculate_slot_size())
        , blockSize_(calculate_block_size())
        , alloc_(0)
    {
    }

    Pool(BackingAllocator&& alloc)
        : allocator_(std::move(alloc))
        , free_(nullptr)
        , block_(nullptr)
        , first_slot_(nullptr)
        , tsize_(calculate_slot_size())
        , blockSize_(calculate_block_size())
        , alloc_(0)
    {
    }

    Pool(const Pool& other)
        : allocator_(other.allocator_)
        , free_(nullptr)
        , block_(nullptr)
        , first_slot_(nullptr)
        , tsize_(other.tsize_)
        , blockSize_(other.blockSize_)
        , alloc_(0)
    {
    }

    // Allocate a single slot for a T object
    T* allocate()
    {
        T* ret = free_;
        if (ret != nullptr) {
            free_ = *reinterpret_cast<T**>(ret);
        } else {
            if (block_ == nullptr || alloc_ >= PoolSize) {
                std::size_t block_alignment = std::max(alignof(Top), alignof(T));
                Top* block = static_cast<Top*>(allocator_.allocate(blockSize_, block_alignment));
                block->next_ = block_;
                alloc_ = 0;
                block_ = block;
                constexpr std::size_t aligned_offset =
                    (sizeof(Top) + alignof(T) - 1) & ~(alignof(T) - 1);
                first_slot_ = reinterpret_cast<char*>(block_) + aligned_offset;
            }

            ret = reinterpret_cast<T*>(first_slot_ + tsize_ * alloc_);
            alloc_++;
        }
        return ret;
    }

    // Return a slot to the free list
    void deallocate(T* t)
    {
        *reinterpret_cast<T**>(t) = free_;
        free_ = t;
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
        Top* current = block_;
        std::size_t block_alignment = std::max(alignof(Top), alignof(T));
        while (current) {
            Top* next = current->next_;
            allocator_.deallocate(current, blockSize_, block_alignment);
            current = next;
        }
    }

private:
    struct Top {
        Top* next_;
    };

    static constexpr std::size_t calculate_slot_size()
    {
        std::size_t min_size = std::max(sizeof(void*), sizeof(T));
        std::size_t alignment = alignof(T);
        return (min_size + alignment - 1) & ~(alignment - 1);
    }

    static constexpr std::size_t calculate_block_size()
    {
        std::size_t slot_size = calculate_slot_size();
        std::size_t header_size = sizeof(Top);
        std::size_t slots_size = PoolSize * slot_size;
        std::size_t alignment = alignof(T);
        std::size_t total_header = (header_size + alignment - 1) & ~(alignment - 1);
        return total_header + slots_size;
    }

    T* free_;
    Top* block_;
    char* first_slot_;
    unsigned int tsize_;
    unsigned int blockSize_;
    std::size_t alloc_;
    BackingAllocator allocator_;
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
