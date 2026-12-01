/-!
# The memory layer: what the allocators promise

**Stated, not used, not yet proved.** The matcher's proofs rely on one
assumption about memory, made in the storage contract
(`Store.orderAlloc_fresh`, `Store.levelAlloc_fresh`): every allocation yields
new, usable memory and damages nothing already allocated. The laws below say
how the allocator hierarchy under the engine (pools on a TLSF heap, or
`malloc`) delivers that; proving them is deferred (PLAN.md O-13).

The engine's memory comes from two allocators, each stated here as a
contract over an abstract view (addresses are `Nat`s; the C works in bytes):

* the **heap** — a TLSF allocator (two-level segregated fit; Masmano et al.,
  ECRTS 2004, as in `tlsf-allocator`): it manages the regions it is given
  (from the OS, added as needed, never a fixed arena) and hands out blocks;
* a **pool** per row type — fixed-size rows carved from chunks the pool
  takes from the heap: the order rows and level rows of the data layer.

What the matcher relies on, and what these laws give:

| need                                   | law                                   |
| -------------------------------------- | ------------------------------------- |
| a block is usable memory, owned once   | `Heap.alloc_some`, `View.WF`          |
| freeing touches nothing else           | `Heap.free_view`                      |
| memory is not lost to fragmentation    | `Heap.alloc_none` (good fit), `slack` |
| growth needs no fixed arena            | `Heap.addRegion_view`                 |
| a row is fresh, and never moves        | `Pool.alloc_some`, `Pool.free_view`   |
| rows live inside the heap's blocks     | `Pool.rows_in_chunks`                 |

Time: TLSF's allocate and free are O(1) — a bitmap search over a word, no
loop over blocks. That is stated of the model (`spec/Mem/Tlsf.lean`), whose
operations are loop-free, and checked of the C syntactically.

No law mentions a capacity. Allocation fails (`none`) only when no free
extent of the regions fits, and then the caller adds a region.
-/

namespace Mae.Mem

/-- A block of addresses `[addr, addr + size)`. -/
structure Blk where
  addr : Nat
  size : Nat
  deriving DecidableEq, Repr

namespace Blk

def stop (b : Blk) : Nat := b.addr + b.size

/-- No address in common. -/
def Disjoint (a b : Blk) : Prop := a.stop ≤ b.addr ∨ b.stop ≤ a.addr

/-- `a` lies inside `r`. -/
def Within (a r : Blk) : Prop := r.addr ≤ a.addr ∧ a.stop ≤ r.stop

theorem Disjoint.symm {a b : Blk} (h : Disjoint a b) : Disjoint b a := Or.symm h

end Blk

/-! ## The heap -/

/-- What a heap holds: the regions it was given, the blocks it handed out. -/
structure View where
  regions : List Blk
  live    : List Blk
  deriving Repr

namespace View

/-- The heap's invariant, as the caller sees it: regions do not overlap,
blocks do not overlap, every block lies in a region and is non-empty. -/
structure WF (v : View) : Prop where
  regions_disjoint : v.regions.Pairwise Blk.Disjoint
  live_disjoint    : v.live.Pairwise Blk.Disjoint
  live_within      : ∀ b ∈ v.live, ∃ r ∈ v.regions, b.Within r
  live_pos         : ∀ b ∈ v.live, 0 < b.size

/-- A free extent: inside a region, overlapping no live block. -/
def Free (v : View) (e : Blk) : Prop :=
  (∃ r ∈ v.regions, e.Within r) ∧ ∀ b ∈ v.live, e.Disjoint b

end View

/-- A TLSF heap.

`slack n al` is the good-fit margin: a free extent of `slack n al` bytes is
always enough for a request of `n` bytes aligned to `al`. TLSF rounds a
request up to the next size class (at most `1/2^SL` above it, `SL` the
second-level bits) and spends a header per block; `slack_le` bounds the
margin by that, so it is not a budget but the allocator's shape. -/
class Heap (H : Type) where
  view      : H → View
  empty     : H
  addRegion : H → Blk → H
  alloc     : H → (n al : Nat) → Option (Nat × H)
  free      : H → Nat → H
  /-- Second-level bits and per-block overhead (header bytes). -/
  slBits    : Nat
  overhead  : Nat
  slack     : Nat → Nat → Nat

  empty_view : view empty = ⟨[], []⟩
  /-- Adding a region (disjoint from the others, non-empty) adds just it. -/
  addRegion_view : ∀ h r, (∀ q ∈ (view h).regions, r.Disjoint q) → 0 < r.size →
    view (addRegion h r) = { view h with regions := r :: (view h).regions }
  /-- A block handed out: aligned, at least the size asked, and the only
  change; with `wf` it lies in a region and overlaps nothing live. -/
  alloc_some : ∀ h n al a h', 0 < n → 0 < al → alloc h n al = some (a, h') →
    a % al = 0 ∧ ∃ sz, n ≤ sz ∧ view h' = { view h with live := ⟨a, sz⟩ :: (view h).live }
  /-- Good fit: allocation fails only if no free extent has `slack n al` bytes. -/
  alloc_none : ∀ h n al, View.WF (view h) → 0 < n → 0 < al → alloc h n al = none →
    ∀ e, (view h).Free e → e.size < slack n al
  /-- Freeing a live block removes exactly it. -/
  free_view : ∀ h b, b ∈ (view h).live →
    view (free h b.addr) = { view h with live := (view h).live.erase b }
  /-- The invariant holds throughout. -/
  wf_empty : View.WF (view empty)
  wf_addRegion : ∀ h r, View.WF (view h) → (∀ q ∈ (view h).regions, r.Disjoint q) →
    0 < r.size → View.WF (view (addRegion h r))
  wf_alloc : ∀ h n al a h', View.WF (view h) → 0 < n → 0 < al →
    alloc h n al = some (a, h') → View.WF (view h')
  wf_free : ∀ h b, View.WF (view h) → b ∈ (view h).live → View.WF (view (free h b.addr))
  /-- The margin is the size-class rounding plus alignment and two headers. -/
  slack_le : ∀ n al, slack n al ≤ n + n / 2 ^ slBits + al + 2 * overhead

/-! ## Pools -/

/-- What a pool holds: the chunks it took from the heap, its live rows. -/
structure PoolView where
  chunks : List Blk
  live   : List Nat
  deriving Repr

/-- A pool of rows of `rowSize` bytes over heap `H`. Rows are addresses;
nothing ever moves a row, so an address is the row's identity for as long as
it is live. -/
class Pool (P : Type) (H : outParam Type) [Heap H] where
  rowSize : Nat
  view    : P → PoolView
  heap    : P → H
  empty   : H → P
  alloc   : P → Option (Nat × P)
  free    : P → Nat → P
  /-- Rows in the chunk the pool takes next when it runs dry (it doubles). -/
  nextChunk : P → Nat

  rowSize_pos : 0 < rowSize
  nextChunk_pos : ∀ p, 0 < nextChunk p
  empty_view : ∀ h, view (empty h) = ⟨[], []⟩
  /-- A row handed out is new: not live before, the only change to the rows. -/
  alloc_some : ∀ p a p', alloc p = some (a, p') →
    a ∉ (view p).live ∧ (view p').live = a :: (view p).live
  /-- Freeing a live row removes exactly it; it may be handed out again. -/
  free_view : ∀ p a, a ∈ (view p).live →
    (view (free p a)).live = (view p).live.erase a
  /-- Rows never move: an operation keeps every other live row where it is
  (immediate from the two laws above — rows are addresses). Rows are whole
  `rowSize` slots of the pool's chunks, distinct rows do not overlap, and
  every chunk is a live block of the heap. -/
  rows_in_chunks : ∀ p a, a ∈ (view p).live →
    ∃ c ∈ (view p).chunks, (⟨a, rowSize⟩ : Blk).Within c ∧ (a - c.addr) % rowSize = 0
  rows_nodup : ∀ p, (view p).live.Nodup
  chunks_live : ∀ p c, c ∈ (view p).chunks → c ∈ (Heap.view (heap p)).live
  /-- Allocation fails only if no row was free and the heap could not supply
  the next chunk. -/
  alloc_none : ∀ p, alloc p = none →
    Heap.alloc (heap p) (nextChunk p * rowSize) rowSize = none

end Mae.Mem
