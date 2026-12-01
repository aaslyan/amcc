import Valloc.C.CostBound
import Valloc.C.Alloc

/-!
# Constant time

Every call of `tlsf_alloc`, `tlsf_free` (and the other heap entry points)
takes at most a fixed number of steps of the semantics, whatever the heap's
state and the arguments: the code they reach has no loops. A step is one
expression node, one statement, or one call; the region source counts as
one step. `pool_alloc` and `pool_free` are bounded the same way when the
pool's chunk source is the heap (`tlsf_chunk_source`); `pool_alloc`'s bound
includes taking a new chunk, and growing the heap for it.

The fuel is the call depth the refinement theorems use.
-/

namespace Valloc.C

/-- No function pointers anywhere: the heap's source is the external oracle. -/
abbrev noFn : List String := []

/-- A pool's chunk source on the heap. -/
abbrev heapChunks : List String := ["tlsf_chunk_alloc_", "tlsf_chunk_free_"]

section

variable {X : Ext} {st : St} {vs : List Val}

theorem tlsf_alloc_steps (hX : ExtSafe noFn X) (hs : ObjSafe noFn st) (hvs : ∀ v ∈ vs, FnIn noFn v) :
    costCall allocProg X 8 "tlsf_alloc" vs st ≤ 1471 :=
  Nat.le_trans (call_bound (P := allocProg) hX 8 "tlsf_alloc" vs st (by decide) hs hvs).1 (by decide)

theorem tlsf_free_steps (hX : ExtSafe noFn X) (hs : ObjSafe noFn st) (hvs : ∀ v ∈ vs, FnIn noFn v) :
    costCall allocProg X 8 "tlsf_free" vs st ≤ 536 :=
  Nat.le_trans (call_bound (P := allocProg) hX 8 "tlsf_free" vs st (by decide) hs hvs).1 (by decide)

theorem tlsf_block_size_steps (hX : ExtSafe noFn X) (hs : ObjSafe noFn st)
    (hvs : ∀ v ∈ vs, FnIn noFn v) : costCall allocProg X 8 "tlsf_block_size" vs st ≤ 13 :=
  Nat.le_trans (call_bound (P := allocProg) hX 8 "tlsf_block_size" vs st (by decide) hs hvs).1 (by decide)

theorem tlsf_add_region_steps (hX : ExtSafe noFn X) (hs : ObjSafe noFn st)
    (hvs : ∀ v ∈ vs, FnIn noFn v) : costCall allocProg X 8 "tlsf_add_region" vs st ≤ 169 :=
  Nat.le_trans (call_bound (P := allocProg) hX 8 "tlsf_add_region" vs st (by decide) hs hvs).1 (by decide)

theorem pool_alloc_steps (hX : ExtSafe heapChunks X) (hs : ObjSafe heapChunks st)
    (hvs : ∀ v ∈ vs, FnIn heapChunks v) : costCall allocProg X 10 "pool_alloc" vs st ≤ 2682 :=
  Nat.le_trans (call_bound (P := allocProg) hX 10 "pool_alloc" vs st (by decide) hs hvs).1 (by decide)

theorem pool_free_steps (hX : ExtSafe heapChunks X) (hs : ObjSafe heapChunks st)
    (hvs : ∀ v ∈ vs, FnIn heapChunks v) : costCall allocProg X 10 "pool_free" vs st ≤ 15 :=
  Nat.le_trans (call_bound (P := allocProg) hX 10 "pool_free" vs st (by decide) hs hvs).1 (by decide)

end

end Valloc.C
