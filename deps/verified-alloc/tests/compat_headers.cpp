// Compiles alloc.h and every compat header as C++ under -Wall -Wextra -Werror
// and exercises each piece once.
#include <tlsf/allocator.hpp>
#include <tlsf/debug.hpp>

#include <cstdio>

int main()
{
    int bad = 0;
    alignas(16) static char buf[1 << 16];
    tlsf::Allocator a(buf, sizeof buf);
    void* p = a.allocate(100, 64);
    if ((reinterpret_cast<std::uintptr_t>(p) & 63u) != 0u) bad++;
    a.deallocate(p);
    if (a.get_stats().current_usage != 0) bad++;

    tlsf::Pool<double, 8> pool;
    double* d = pool.construct(2.5);
    if (*d != 2.5) bad++;
    pool.destroy(d);

    tlsf::Vector<int> v;
    for (int i = 0; i < 1000; i++) v.push_back(i);
    if (v[999] != 999) bad++;
    auto u = tlsf::make_unique<int>(7);
    if (*u != 7) bad++;

    std::printf("%s\n", bad ? "FAIL" : "ok");
    return bad != 0 ? 1 : 0;
}
