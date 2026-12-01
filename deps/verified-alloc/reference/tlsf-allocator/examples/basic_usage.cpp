// Basic usage example for TLSF Allocator Library

#include <tlsf/allocator.hpp>
#include <iostream>

int main()
{
    std::cout << "=== TLSF Allocator Library - Basic Usage ===\n\n";

    // Example 1: Direct TLSF allocator usage
    std::cout << "1. Direct TLSF allocator:\n";
    {
        // Create a 1MB memory pool
        constexpr size_t POOL_SIZE = 1024 * 1024;
        auto pool = std::make_unique<char[]>(POOL_SIZE);

        // Initialize the TLSF allocator with the pool
        tlsf::Allocator alloc(pool.get(), POOL_SIZE);

        // Allocate some memory
        void* ptr1 = alloc.allocate(256);
        void* ptr2 = alloc.allocate(512);
        void* ptr3 = alloc.allocate(1024, 64); // 64-byte aligned

        std::cout << "   Allocated 256, 512, and 1024 bytes\n";
        std::cout << "   Utilization: " << alloc.get_utilization() << "%\n";

        // Deallocate
        alloc.deallocate(ptr1);
        alloc.deallocate(ptr2);
        alloc.deallocate(ptr3);

        std::cout << "   After deallocation: " << alloc.get_utilization() << "%\n\n";
    }

    // Example 2: Pool allocator for fixed-size objects
    std::cout << "2. Pool allocator for fixed-size objects:\n";
    {
        struct GameObject {
            float x, y, z;
            int id;
            char name[32];
        };

        // Create a pool for GameObjects with 256 slots per block
        tlsf::Pool<GameObject, 256> pool;

        // Allocate and construct objects
        auto* obj1 = pool.construct();
        obj1->x = 1.0f; obj1->y = 2.0f; obj1->z = 3.0f;
        obj1->id = 1;

        auto* obj2 = pool.construct();
        obj2->id = 2;

        std::cout << "   Created 2 GameObjects\n";

        // Objects are automatically destroyed when pool goes out of scope
        pool.destroy(obj1);
        pool.destroy(obj2);
        std::cout << "   Destroyed objects\n\n";
    }

    // Example 3: STL containers with TLSF backing
    std::cout << "3. STL containers with TLSF:\n";
    {
        // Vector using TLSF allocator
        tlsf::Vector<int> numbers;
        for (int i = 0; i < 1000; ++i) {
            numbers.push_back(i);
        }
        std::cout << "   Vector with " << numbers.size() << " elements\n";

        // Map using TLSF allocator
        tlsf::UnorderedMap<std::string, int> scores;
        scores["Alice"] = 100;
        scores["Bob"] = 85;
        scores["Charlie"] = 92;
        std::cout << "   Map with " << scores.size() << " entries\n";

        // Queue using TLSF allocator
        tlsf::Queue<int> queue;
        for (int i = 0; i < 100; ++i) {
            queue.push(i);
        }
        std::cout << "   Queue with 100 elements\n\n";
    }

    // Example 4: Smart pointers with TLSF
    std::cout << "4. Smart pointers with TLSF:\n";
    {
        struct Resource {
            int data[256];
            Resource() { std::cout << "      Resource constructed\n"; }
            ~Resource() { std::cout << "      Resource destroyed\n"; }
        };

        // Create a unique_ptr backed by TLSF
        auto resource = tlsf::make_unique<Resource>();
        std::cout << "   Created unique_ptr<Resource>\n";

        // Create an array
        auto array = tlsf::make_unique_array<int>(1000);
        for (int i = 0; i < 1000; ++i) {
            array.get()[i] = i;
        }
        std::cout << "   Created array of 1000 ints\n";

        // Resources are automatically freed when pointers go out of scope
    }

    // Example 5: Global allocator statistics
    std::cout << "\n5. Global allocator statistics:\n";
    {
        const auto& stats = tlsf::DefaultGlobalAllocator::get_stats();
        std::cout << "   Total allocations: " << stats.allocation_count << "\n";
        std::cout << "   Total deallocations: " << stats.deallocation_count << "\n";
        std::cout << "   Peak usage: " << stats.peak_usage << " bytes\n";
        std::cout << "   Current usage: " << stats.current_usage << " bytes\n";
        std::cout << "   Utilization: " << tlsf::DefaultGlobalAllocator::get_utilization() << "%\n";
    }

    std::cout << "\n=== Done ===\n";
    return 0;
}
