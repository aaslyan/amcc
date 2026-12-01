// Shared test infrastructure for TLSF allocator tests
#pragma once

#include <cstdio>

inline int tests_passed = 0;
inline int tests_failed = 0;

#define TEST(name) \
    printf("  %-55s ", name); \
    fflush(stdout);

#define PASS() \
    do { printf("\033[32mPASS\033[0m\n"); tests_passed++; } while(0)

#define FAIL(msg) \
    do { printf("\033[31mFAIL\033[0m - %s\n", msg); tests_failed++; return; } while(0)

#define ASSERT(cond, msg) \
    do { if (!(cond)) FAIL(msg); } while(0)

inline void print_test_banner(const char* title)
{
    printf("\n");
    printf("======================================================================\n");
    printf("  %s\n", title);
    printf("======================================================================\n\n");
}

inline void print_test_results()
{
    printf("\n======================================================================\n");
    printf("  RESULTS: %d passed, %d failed\n", tests_passed, tests_failed);
    printf("======================================================================\n\n");
}
