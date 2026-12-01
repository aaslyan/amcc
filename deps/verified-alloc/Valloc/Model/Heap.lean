import Valloc.Contract
import Valloc.Model.Params

/-!
# The TLSF heap, as a program

An executable model of `alloc.h`'s heap that makes the same choices as the
C (docs/DESIGN.md §3a), so it returns the same addresses; the differential
test compares them.

State:

* per region, the physical block list (header address, payload size,
  free), from the first block up to, not including, the sentinel;
* per size class, the free list, head first (LIFO, as in the basis);
* `live`: the blocks handed out, newest first (the laws' view).

Flags, `prev_phys` and the free-list links are not stored; the C's
representation relation derives them. The bitmaps are not stored either:
the search for "the first non-empty class at or above `c`" is what the
C's bitmap search computes, which the refinement proves.

Operations given bad input (a region overlapping another, a free of an
address that isn't live) leave the state alone, so every state the
operations reach satisfies the invariant (`Valloc.Model.Inv`). The laws
quantify only over the good cases.
-/

namespace Valloc.Model

/-- A block: header address, payload size, free or used. -/
structure Block where
  addr : Nat
  size : Nat
  free : Bool
  deriving DecidableEq, Repr

namespace Block

/-- The payload, as the laws see a live block. -/
def payload (b : Block) : Blk := ⟨b.addr + hdr, b.size⟩

/-- Header and payload. -/
def span (b : Block) : Blk := ⟨b.addr, hdr + b.size⟩

/-- Where the next physical header is. -/
def stop (b : Block) : Nat := b.addr + hdr + b.size

end Block

structure Region where
  base   : Nat
  len    : Nat
  blocks : List Block
  deriving Repr

namespace Region

def toBlk (R : Region) : Blk := ⟨R.base, R.len⟩

/-- The first header, after padding to 8. -/
def start (R : Region) : Nat := R.base + pad R.base

/-- Bytes from `start` to the end of the sentinel. -/
def usable (R : Region) : Nat := (R.len - pad R.base) / 8 * 8

/-- The sentinel header. -/
def sentinel (R : Region) : Nat := R.start + R.usable - hdr

/-- Large enough to hold a block. -/
def big (R : Region) : Bool := pad R.base + 48 ≤ R.len

def hasBlock (a : Nat) (R : Region) : Bool := R.blocks.any (·.addr == a)

end Region

structure State where
  regions : List Region
  lists   : Array (List Nat)
  live    : List Blk
  deriving Repr, Inhabited

/-- Split a list at the first element satisfying `p`. -/
def splitBy {α : Type} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | x :: xs => if p x then some ([], x, xs) else
      (splitBy p xs).map fun (l, y, r) => (x :: l, y, r)

namespace State

def empty : State := ⟨[], Array.replicate classes [], []⟩

def getList (s : State) (c : Nat) : List Nat := s.lists.getD c []

def setList (s : State) (c : Nat) (l : List Nat) : State :=
  { s with lists := s.lists.setIfInBounds c l }

/-- Put a free block at the head of its class list. -/
def push (s : State) (b : Block) : State :=
  s.setList (insertClass b.size) (b.addr :: s.getList (insertClass b.size))

/-- Unlink a free block from its class list. -/
def unlink (s : State) (b : Block) : State :=
  s.setList (insertClass b.size) ((s.getList (insertClass b.size)).erase b.addr)

/-- The first non-empty class at or above `c`. -/
def search (s : State) (c : Nat) : Option Nat :=
  (List.range' c (classes - c)).find? fun i => !(s.getList i).isEmpty

/-- The view the laws see. -/
def view (s : State) : View := ⟨s.regions.map Region.toBlk, s.live⟩

/-- Every block, region by region, in physical order. -/
def allBlocks (s : State) : List Block := s.regions.flatMap (·.blocks)

end State

/-- `al` is a power of two no larger than `2^30`. -/
def pow2 (al : Nat) : Bool := (List.range 31).any fun k => al == 2 ^ k

/-- The gap before an aligned payload: the payload moves from `b + 16` to
the first `al`-aligned address at least 32 bytes further. -/
def gap (addr al : Nat) : Nat := 32 + (al - (addr + hdr + 32) % al) % al

/-- Alignment above 8: split off the bytes before the aligned payload as a
free block, pushed on its list. Returns the state, the leading piece (if
any) and the rest of `b`. -/
def carveLead (s : State) (b : Block) (al : Nat) : State × List Block × Block :=
  if al ≤ 8 then (s, [], b) else
    let g := gap b.addr al
    let l : Block := ⟨b.addr, g - hdr, true⟩
    (s.push l, [l], ⟨b.addr + g, b.size - g, true⟩)

/-- Split off what lies beyond `sz` bytes if it can hold a block, push it,
and mark the rest used. Returns the state, the pieces and the used block. -/
def carveTrail (s : State) (r : Block) (sz : Nat) : State × List Block × Block :=
  if sz + hdr + blockMin ≤ r.size then
    let u : Block := ⟨r.addr, sz, false⟩
    let t : Block := ⟨r.addr + hdr + sz, r.size - sz - hdr, true⟩
    (s.push t, [u, t], u)
  else
    let u : Block := { r with free := false }
    (s, [u], u)

/-- Carve a request out of free block `b` (already unlinked): the state with
the leftover pieces pushed (leading piece first, as in the C), the blocks
replacing `b`, and the used block. -/
def carve (s : State) (b : Block) (sz al : Nat) : State × List Block × Block :=
  let x := carveLead s b al
  let y := carveTrail x.1 x.2.2 sz
  (y.1, x.2.1 ++ y.2.1, y.2.2)

/-- Replace the block at address `a` (in whichever region holds it) by
what `f` makes of its neighbours. `f` gets the blocks before it in the
region, the block, and the blocks after it, and returns the new block list
and a result. -/
def State.modifyAt {β : Type} (s : State) (a : Nat)
    (f : List Block → Block → List Block → Option (State × List Block × β)) :
    Option (State × β) :=
  match splitBy (Region.hasBlock a) s.regions with
  | none => none
  | some (rp, R, rq) =>
    match splitBy (·.addr == a) R.blocks with
    | none => none
    | some (bp, b, bq) =>
      match f bp b bq with
      | none => none
      | some (s', bs, x) =>
        some ({ s' with regions := rp ++ { R with blocks := bs } :: rq }, x)

/-- One allocation attempt over the current regions (no growth). -/
def allocate (s : State) (n al : Nat) : Option (Nat × State) :=
  if n = 0 ∨ !pow2 al ∨ 2 ^ 30 < n + al then none else
  let sz := adjust n
  let t := need n al
  let ci := searchClass t
  if classes ≤ ci then none else
  match s.search ci with
  | none => none
  | some c =>
    match s.getList c with
    | [] => none
    | a :: rest =>
      let s1 := s.setList c rest
      let r := s1.modifyAt a fun bp b bq =>
        if b.free then
          some ((carve s1 b sz al).1, bp ++ (carve s1 b sz al).2.1 ++ bq, (carve s1 b sz al).2.2)
        else none
      r.map fun (s2, u) => (u.addr + hdr, { s2 with live := u.payload :: s.live })

/-- Merge a block being freed with the previous block if that is free
(unlinking it). Returns the state, the blocks before, and the merged block. -/
def mergePrev (s : State) (bp : List Block) (b : Block) : State × List Block × Block :=
  match bp.getLast? with
  | some q =>
    if q.free then (s.unlink q, bp.dropLast, ⟨q.addr, q.size + hdr + b.size, true⟩)
    else (s, bp, { b with free := true })
  | none => (s, bp, { b with free := true })

/-- Merge with the next block if that is free (unlinking it). Returns the
state, the blocks after, and the merged block. -/
def mergeNext (s : State) (m : Block) (bq : List Block) : State × List Block × Block :=
  match bq with
  | q :: qs =>
    if q.free then (s.unlink q, qs, ⟨m.addr, m.size + hdr + q.size, true⟩)
    else (s, bq, m)
  | [] => (s, bq, m)

/-- Free the block whose payload starts at `p`, merging it with free
neighbours. Anything else leaves the state alone. -/
def release (s : State) (p : Nat) : State :=
  if p < hdr then s else
  let r := s.modifyAt (p - hdr) fun bp b bq =>
    if b.free then none else
      let x := mergePrev s bp b
      let y := mergeNext x.1 x.2.2 bq
      some (y.1.push y.2.2, x.2.1 ++ y.2.2 :: y.2.1, b.payload)
  match r with
  | none => s
  | some (s', pl) => { s' with live := s.live.erase pl }

/-- The block a fresh region starts with, if it is large enough. -/
def firstBlock (r : Blk) : List Block :=
  if pad r.addr + 48 ≤ r.size then
    [⟨r.addr + pad r.addr, (r.size - pad r.addr) / 8 * 8 - 2 * hdr, true⟩]
  else []

/-- A region the heap can take: non-empty, at most `2^30` bytes, and
disjoint from the regions it has. -/
def State.fresh (s : State) (r : Blk) : Bool :=
  0 < r.size && r.size ≤ maxRegion &&
    s.regions.all fun R => r.stop ≤ R.base || R.base + R.len ≤ r.addr

def addRegion (s : State) (r : Blk) : State :=
  if s.fresh r then
    let bs := firstBlock r
    let s' : State := { s with regions := ⟨r.addr, r.size, bs⟩ :: s.regions }
    match bs with
    | [b] => s'.push b
    | _ => s'
  else s

/-- The region size `tlsf_alloc` asks the source for when it grows. -/
def growSize (n al : Nat) : Nat := need n al + need n al / 32 + 64

/-- The region size `tlsf_alloc` asks the source for: `growSize n al`, at
least the heap's growth size `grow`, at most `2^30`. -/
def request (n al grow : Nat) : Nat := min maxRegion (max grow (growSize n al))

/-- `tlsf_alloc` with a region source: one attempt; if it fails, ask `src`
for `request n al grow` bytes, add the region it gives (its base address)
and try once more. The state comes back in every case: a region added and
still too small for the request stays in the heap, as in the C. -/
def allocGrow (s : State) (n al grow : Nat) (src : Nat → Option Nat) : Option Nat × State :=
  match allocate s n al with
  | some (p, s') => (some p, s')
  | none =>
    if n = 0 ∨ !pow2 al ∨ 2 ^ 30 < n + al then (none, s) else
    match src (request n al grow) with
    | none => (none, s)
    | some b =>
      match allocate (addRegion s ⟨b, request n al grow⟩) n al with
      | some (p, s') => (some p, s')
      | none => (none, addRegion s ⟨b, request n al grow⟩)

end Valloc.Model
