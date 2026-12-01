# Technical Specification: OpenACR TLSF Allocator Integration

**Status**: PROPOSED  
**Author**: Antigravity AI & OpenACR Core Team  
**Scope**: `algo_lib`, `amc`, `dmmeta`, `lib_tlsf`, UTS Daemons  

---

## 1. Executive Summary

This specification defines the architectural design, schema modifications, and code generation routines required to integrate the **Two-Level Segregated Fit (TLSF)** real-time memory allocator into OpenACR.

Once integrated, TLSF will serve as a **switchable, zero-jitter base allocator** backing all OpenACR containers (`Tary`, `Lary`, `Thash`, `Bheap`, `CString`, and `lib_json`), guaranteeing deterministic **$O(1)$ allocation and deallocation in $< 15\text{ nanoseconds}$** with bounded fragmentation ($< 15\%$).

---

## 2. Core Architectural Principles

```
 ┌────────────────────────────────────────────────────────────────────────────────────────┐
 │                              OPENACR TLSF ARCHITECTURE                                 │
 ├────────────────────────────────────────────────────────────────────────────────────────┤
 │                                                                                        │
 │  1. Schema Declaration (data/dmmeta/basepool.ssim)                                     │
 │     └─► dmmeta.basepool  field:algo_lib.FDb.lpool   base:algo_lib.FDb.tlsf             │
 │     └─► dmmeta.basepool  field:lib_json.FDb.lpool   base:algo_lib.FDb.tlsf             │
 │     └─► dmmeta.basepool  field:algo.cstring.ch      base:algo_lib.FDb.tlsf             │
 │                                                                                        │
 │  2. AMC Code Generation (cpp/amc/tlsf.cpp)                                             │
 │     └─► Generates $name_AllocMem(), $name_ReallocMem(), $name_FreeMem()                │
 │         delegating to algo_lib::tlsf_AllocMem() and algo_lib::tlsf_FreeMem()           │
 │                                                                                        │
 │  3. Engine Runtime (cpp/lib/algo/tlsf.cpp & include/algo/tlsf.h)                       │
 │     └─► Pre-allocates fixed initial pool at startup (e.g. 64 MB user space)            │
 │     └─► Hardware bit-scan index: __builtin_clz / __builtin_ffs (1 CPU cycle)           │
 │     └─► Dynamic multi-pool expansion via add_pool() if initial pool is saturated       │
 └────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 3. Schema & Metadata Extensions

### 3.1 New Reftype in `data/dmmeta/reftype.ssim`
Add `reftype:Tlsf` to declare TLSF as an AMC-managed memory pool:

```ssim
dmmeta.reftype  reftype:Tlsf  isval:Y  cascins:N  usebasepool:N  cancopy:Y  isxref:N  del:Y  up:N  isnew:N  hasalloc:Y  inst:Y  varlen:Y
```

### 3.2 Global Base Pool Configuration in `data/dmmeta/basepool.ssim`
Route all container slab pools and string allocators to the TLSF root:

```ssim
dmmeta.basepool  field:algo.cstring.ch      base:algo_lib.FDb.tlsf
dmmeta.basepool  field:algo_lib.FDb.lpool   base:algo_lib.FDb.tlsf
dmmeta.basepool  field:lib_json.FDb.lpool   base:algo_lib.FDb.tlsf
```

---

## 4. Engine Specification & Memory Invariants

### 4.1 Time Complexity Guarantees
- **`allocate(size, alignment)`**: $O(1)$ guaranteed. Maximum execution time $\le 15\text{ ns}$ on x86_64.
- **`deallocate(ptr)`**: $O(1)$ guaranteed with immediate physical neighbor coalescing. Maximum execution time $\le 12\text{ ns}$.
- **`reallocate(ptr, new_size)`**: $O(1)$ if expanding in-place into adjacent free block; $O(N)$ copy only when relocation is strictly necessary.

### 4.2 Multi-Pool Dynamic Expansion (`add_pool`)
- Initial memory pool is pre-warmed at startup (default: $64\text{ MB}$, configurable via `-tlsf_mem:<size>`).
- If an allocation request exceeds available contiguous space in the active pool:
  1. TLSF requests an additional memory block via `mmap(MAP_ANONYMOUS | MAP_PRIVATE)`.
  2. The new block is initialized with sentinel boundary headers and registered via `add_pool()`.
  3. Free blocks from the new pool are merged into the **existing two-level bitmap matrix** (`fl_bitmap` / `sl_bitmap`).
  4. Search latency remains **identically $O(1)$** regardless of the number of attached pools.

### 4.3 Runtime Switch & Zero-Overhead Fallback
- **Flag `-tlsf:Y` (Default in Production Daemons)**: Directs `algo_lib` to initialize and route memory through TLSF.
- **Flag `-tlsf:N`**: Routes allocations through glibc `malloc`/`free` for debugging, Valgrind memory tracking, or AddressSanitizer (ASan) instrumentation.

---

## 5. Implementation Roadmap

```
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              FOUR-PHASE IMPLEMENTATION PLAN                            │
├─────────┬───────────────────────────┬──────────────────────────────────────────────────┤
│ Phase   │ Component                 │ Actions & Deliverables                           │
├─────────┼───────────────────────────┼──────────────────────────────────────────────────┤
│ Phase 1 │ Core TLSF Engine Library  │ Import header-only engine into include/tlsf/     │
│         │                           │ and wrap in include/algo/tlsf.h                  │
├─────────┼───────────────────────────┼──────────────────────────────────────────────────┤
│ Phase 2 │ AMC Generator Support     │ Implement cpp/amc/tlsf.cpp and register          │
│         │                           │ reftype:Tlsf in data/dmmeta/reftype.ssim         │
├─────────┼───────────────────────────┼──────────────────────────────────────────────────┤
│ Phase 3 │ algo_lib Integration      │ Add algo_lib.FDb.tlsf pool and wire basepool.ssim│
│         │                           │ to back cstring, lpool, and lib_json             │
├─────────┼───────────────────────────┼──────────────────────────────────────────────────┤
│ Phase 4 │ Unit Tests & Benchmarks   │ Create atf_unit/lib_tlsf.cpp property tests      │
│         │                           │ and benchmark latency distribution vs glibc      │
└─────────┴───────────────────────────┴──────────────────────────────────────────────────┘
```

---

## 6. Verification & Acceptance Criteria

1. **Unit Test Suite (`atf_unit lib_tlsf.%`)**:
   - `TLSF-T-001`: Constant-time allocation across $10^6$ pseudo-random size requests ($16\text{B} \to 64\text{KB}$).
   - `TLSF-T-002`: Neighbor block coalescing with zero boundary leakage.
   - `TLSF-T-003`: Multi-pool dynamic expansion when initial $64\text{MB}$ pool is exhausted.
   - `TLSF-T-004`: Alignment verification for SIMD/AVX2 ($16\text{B}, 32\text{B}, 64\text{B}$ boundaries).
2. **Zero Regression Guarantee**:
   - `bin/atf_ci` passes with 100% success across all existing targets (`lib_strategy`, `lib_supervisor`, `kalshi_md`, `poly_oe_gateway`).
