/-!
# The allocator laws

What a heap and a pool promise, over an abstract view. Addresses are byte
addresses (`Nat`). Users cite these laws through `[Heap H]` and
`[Pool P H]`; they never open the model or the C semantics.

Moved from the exchange's `spec/Mem/Contract.lean`; every change from that
text is listed, with its reason, in `docs/CONTRACT.md`.

* the **heap** is a TLSF allocator (two-level segregated fit; Masmano et
  al., ECRTS 2004, as in `tlsf-allocator`): it manages the regions it is
  given (from the OS, added as needed, never a fixed arena) and hands out
  blocks;
* a **pool** hands out fixed-size rows carved from chunks it takes from a
  heap. One heap serves every pool: pool operations take the heap and
  return it.

| need                                   | law                                     |
| -------------------------------------- | --------------------------------------- |
| a block is usable memory, owned once   | `Heap.alloc_some`, `View.WF`            |
| freeing touches nothing else           | `Heap.free_view`                        |
| memory is not lost to fragmentation    | `Heap.alloc_none` (good fit), `slack_le`|
| growth needs no fixed arena            | `Heap.addRegion_view`, `alloc_addRegion`|
| a row is fresh, and never moves        | `Pool.alloc_some`, `Pool.free_view`     |
| rows live inside the heap's blocks     | `Pool.rows_in_chunks`, `chunks_live`    |
| hot-path allocations cannot fail       | `Pool.alloc_avail`, `Pool.reserve_ok`   |

Time: the C's `tlsf_alloc`, `tlsf_free`, `pool_alloc` and `pool_free` have
no loops (bit scans over one word are single steps), which is checked of
the C syntactically.
-/

namespace Valloc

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

/-- `n` is a power of two. -/
def IsPow2 (n : Nat) : Prop := ∃ k, n = 2 ^ k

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
request up to the next size class (at most `1/2^slBits` above it) and
spends a header per block; `slack_le` bounds the margin by that, so it is
not a budget but the allocator's shape.

`growSize n al` is how large a fresh region must be for the request to
succeed once the region is added.

`grow` is allocation as `tlsf_alloc` does it: a fit over the regions the
heap has; if that fails, one region from the heap's region source and one
more fit. The source is the heap's: it may give nothing. -/
class Heap (H : Type) where
  view      : H → View
  empty     : H
  addRegion : H → Blk → H
  alloc     : H → (n al : Nat) → Option (Nat × H)
  grow      : H → (n al : Nat) → Option Nat × H
  free      : H → Nat → H
  /-- Second-level bits, per-block overhead (header bytes), largest region. -/
  slBits    : Nat
  overhead  : Nat
  maxRegion : Nat
  slack     : Nat → Nat → Nat
  growSize  : Nat → Nat → Nat

  empty_view : view empty = ⟨[], []⟩
  /-- Adding a region (disjoint from the others, non-empty, not too large)
  adds just it. -/
  addRegion_view : ∀ h r, (∀ q ∈ (view h).regions, r.Disjoint q) → 0 < r.size →
    r.size ≤ maxRegion →
    view (addRegion h r) = { view h with regions := r :: (view h).regions }
  /-- A block handed out: aligned, at least the size asked, and the only
  change; with `wf` it lies in a region and overlaps nothing live. -/
  alloc_some : ∀ h n al a h', 0 < n → IsPow2 al → alloc h n al = some (a, h') →
    a % al = 0 ∧ ∃ sz, n ≤ sz ∧ view h' = { view h with live := ⟨a, sz⟩ :: (view h).live }
  /-- Good fit: allocation fails only if no free extent has `slack n al` bytes. -/
  alloc_none : ∀ h n al, View.WF (view h) → 0 < n → IsPow2 al → alloc h n al = none →
    ∀ e, (view h).Free e → e.size < slack n al
  /-- Growing works: after adding a fresh region of `growSize n al` bytes,
  the request succeeds. -/
  alloc_addRegion : ∀ h r n al, View.WF (view h) → (∀ q ∈ (view h).regions, r.Disjoint q) →
    0 < n → IsPow2 al → growSize n al ≤ r.size → r.size ≤ maxRegion →
    (alloc (addRegion h r) n al).isSome
  /-- Growing first uses the regions the heap has. -/
  grow_fit : ∀ h n al a h', alloc h n al = some (a, h') → grow h n al = (some a, h')
  /-- A block handed out by `grow`: aligned, at least the size asked, and the
  only change besides at most one new region. -/
  grow_some : ∀ h n al a h', grow h n al = (some a, h') →
    a % al = 0 ∧ ∃ sz rs, n ≤ sz ∧ rs.length ≤ 1 ∧
      view h' = ⟨rs ++ (view h).regions, ⟨a, sz⟩ :: (view h).live⟩
  /-- `grow` fails only if the plain fit failed and the source gave nothing,
  or gave a region too small for the request (it stays in the heap). -/
  grow_none : ∀ h n al h', grow h n al = (none, h') →
    alloc h n al = none ∧ (view h' = view h ∨
      ∃ r, r.size < growSize n al ∧ view h' = { view h with regions := r :: (view h).regions })
  /-- Freeing a live block removes exactly it. -/
  free_view : ∀ h b, b ∈ (view h).live →
    view (free h b.addr) = { view h with live := (view h).live.erase b }
  /-- The invariant holds throughout. -/
  wf_empty : View.WF (view empty)
  wf_addRegion : ∀ h r, View.WF (view h) → (∀ q ∈ (view h).regions, r.Disjoint q) →
    0 < r.size → r.size ≤ maxRegion → View.WF (view (addRegion h r))
  wf_alloc : ∀ h n al a h', View.WF (view h) → 0 < n → IsPow2 al →
    alloc h n al = some (a, h') → View.WF (view h')
  wf_grow : ∀ h n al o h', View.WF (view h) → grow h n al = (o, h') → View.WF (view h')
  wf_free : ∀ h b, View.WF (view h) → b ∈ (view h).live → View.WF (view (free h b.addr))
  /-- The margin is the size-class rounding plus alignment and headers. -/
  slack_le : ∀ n al, IsPow2 al → slack n al ≤ n + n / 2 ^ slBits + 2 * al + 5 * overhead

/-! ## Pools -/

/-- What a pool holds: the chunks it took from the heap, its live rows. -/
structure PoolView where
  chunks : List Blk
  live   : List Nat
  deriving Repr

/-- The pool's chunks are live blocks of heap `h`. Every law that touches
the heap assumes this of the heap the pool's operations run on. -/
def Linked {H : Type} [Heap H] (pv : PoolView) (h : H) : Prop :=
  ∀ c ∈ pv.chunks, c ∈ (Heap.view h).live

/-- A pool of rows of `rowSize` bytes, aligned to `rowAlign`, in chunks of
`rows` rows, over a heap `H` that the caller passes in. The pool takes its
chunks with `Heap.grow`, so the heap may grow from its region source when a
pool needs a chunk. Rows are addresses; nothing ever moves a row, so an
address is the row's identity for as long as it is live.

`avail p` counts the rows the pool can hand out without the heap.
`reserve p h k` makes it at least `k`; its `Bool` says whether it did.
`destroy` gives every chunk back to the heap. -/
class Pool (P : Type) (H : outParam Type) [Heap H] where
  rowSize  : Nat
  rowAlign : Nat
  rows     : Nat
  view     : P → PoolView
  avail    : P → Nat
  empty    : P
  alloc    : P → H → Option Nat × P × H
  free     : P → Nat → P
  reserve  : P → H → Nat → Bool × P × H
  destroy  : P → H → P × H

  rowSize_pos : 0 < rowSize
  rows_pos : 0 < rows
  rowAlign_pow2 : IsPow2 rowAlign
  empty_view : view empty = ⟨[], []⟩
  avail_empty : avail empty = 0
  /-- A row handed out is new: not live before, the only change to the rows.
  The pool either used a row it had (`avail` drops by one, heap untouched)
  or took one chunk of `rows * rowSize + 8` bytes with `Heap.grow`. -/
  alloc_some : ∀ p h a p' h', View.WF (Heap.view h) → Linked (view p) h →
    alloc p h = (some a, p', h') →
    a ∉ (view p).live ∧ (view p').live = a :: (view p).live ∧
    ((h' = h ∧ (view p').chunks = (view p).chunks ∧ avail p' + 1 = avail p) ∨
     (avail p = 0 ∧ avail p' + 1 = rows ∧
      ∃ c, Heap.grow h (rows * rowSize + 8) rowAlign = (some c.addr, h') ∧
        (Heap.view h').live = c :: (Heap.view h).live ∧
        (view p').chunks = c :: (view p).chunks))
  /-- A row the pool has is handed out without the heap. -/
  alloc_avail : ∀ p h, View.WF (Heap.view h) → Linked (view p) h → 0 < avail p →
    ∃ a p', alloc p h = (some a, p', h)
  /-- Allocation fails only if the pool had no row and the heap could not
  supply the next chunk, even by growing; the pool is unchanged and the heap
  is what that attempt left. -/
  alloc_none : ∀ p h p' h', View.WF (Heap.view h) → Linked (view p) h → alloc p h = (none, p', h') →
    avail p = 0 ∧ p' = p ∧ Heap.grow h (rows * rowSize + 8) rowAlign = (none, h')
  /-- Freeing a live row removes exactly it; it may be handed out again. -/
  free_view : ∀ p a, a ∈ (view p).live →
    view (free p a) = { view p with live := (view p).live.erase a } ∧
    avail (free p a) = avail p + 1
  /-- `reserve` takes chunks from the heap until `k` rows are available; it
  fails only when the heap cannot supply a chunk, even by growing. The heap
  gains exactly the chunks the pool gains, and possibly regions. -/
  reserve_view : ∀ p h k b p' h', View.WF (Heap.view h) → Linked (view p) h →
    reserve p h k = (b, p', h') →
    (view p').live = (view p).live ∧
    ∃ cs rs, (view p').chunks = cs ++ (view p).chunks ∧
      Heap.view h' = ⟨rs ++ (Heap.view h).regions, cs ++ (Heap.view h).live⟩
  reserve_ok : ∀ p h k p' h', View.WF (Heap.view h) → Linked (view p) h →
    reserve p h k = (true, p', h') → k ≤ avail p'
  /-- On failure the last chunk request failed: from some heap `h₀` along the
  way, `Heap.grow` gave no chunk and left `h'`. -/
  reserve_fail : ∀ p h k p' h', View.WF (Heap.view h) → Linked (view p) h →
    reserve p h k = (false, p', h') →
    ∃ h₀, View.WF (Heap.view h₀) ∧ Heap.grow h₀ (rows * rowSize + 8) rowAlign = (none, h')
  /-- `destroy` frees every chunk and leaves an empty pool. -/
  destroy_view : ∀ p h p' h', View.WF (Heap.view h) → Linked (view p) h →
    destroy p h = (p', h') →
    view p' = ⟨[], []⟩ ∧ avail p' = 0 ∧
    Heap.view h' = { Heap.view h with
      live := (view p).chunks.foldl (fun l c => l.erase c) (Heap.view h).live }
  /-- Rows are whole `rowSize` slots of the pool's chunks, aligned to
  `rowAlign`; distinct live rows are distinct addresses; the operations keep
  the chunks live in the heap they ran on. -/
  rows_in_chunks : ∀ p a, a ∈ (view p).live →
    ∃ c ∈ (view p).chunks, (⟨a, rowSize⟩ : Blk).Within c ∧ (a - c.addr) % rowSize = 0
  row_aligned : ∀ p a, a ∈ (view p).live → a % rowAlign = 0
  rows_nodup : ∀ p, (view p).live.Nodup

/-! ## Consequences users cite -/

/-- Operations that only add live blocks to the heap (another pool's
allocation, a plain heap allocation) keep a pool linked. -/
theorem Linked.mono {H : Type} [Heap H] {pv : PoolView} {h h' : H}
    (hl : Linked pv h) (hm : ∀ b ∈ (Heap.view h).live, b ∈ (Heap.view h').live) :
    Linked pv h' :=
  fun c hc => hm c (hl c hc)

end Valloc
