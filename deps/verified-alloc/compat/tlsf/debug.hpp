// TLSF Allocator Library - Shared Debug Macros
// Provides common debug assertions and print macros

#pragma once

#ifdef TLSF_DEBUG
#include <cassert>
#include <iostream>
#define TLSF_ASSERT(condition, msg) assert((condition) && (msg))
#define TLSF_DEBUG_PRINT(msg) std::cout << "[TLSF DEBUG] " << msg << std::endl
#else
#define TLSF_ASSERT(condition, msg)
#define TLSF_DEBUG_PRINT(msg)
#endif
