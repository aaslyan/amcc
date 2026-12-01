// TLSF Allocator Library - Main Header
// A high-performance C++17 memory allocator library
//
// Features:
// - TLSF (Two-Level Segregated Fit) allocator with O(1) allocation/deallocation
// - Fixed-size object pool allocator
// - STL-compatible allocators and container aliases
// - Thread-local global allocator with configurable pool size
// - Smart pointer support with custom deleters
//
// Usage:
//   #include <tlsf/allocator.hpp>
//
//   // Use TLSF directly with your own memory pool
//   char pool[1024 * 1024];
//   tlsf::Allocator alloc(pool, sizeof(pool));
//   void* ptr = alloc.allocate(128);
//   alloc.deallocate(ptr);
//
//   // Use global thread-local allocator
//   auto ptr = tlsf::make_unique<MyClass>(args...);
//   tlsf::Vector<int> vec;
//
//   // Configure pool size before including stl.hpp:
//   #define TLSF_DEFAULT_POOL_SIZE (128 * 1024 * 1024)  // 128MB
//   #include <tlsf/stl.hpp>

#pragma once

#include "tlsf.hpp"
#include "pool.hpp"
#include "stl.hpp"
