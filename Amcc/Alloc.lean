import Amcc.CSubset.Value
import Valloc.Contract

/-!
# The allocator oracle, from the verified allocator

`Stmt.alloc` asks the program's allocator (`CSubset.Alloc`) whether it
grants a request, given everything asked of it before; block identities are
the store's own. This module builds that allocator from an allocator with a
state (`Machine`), and the state from the verified allocator's heap and
pools (`~/verified-alloc`, `Valloc.Contract`): `ofValloc`.

The verified allocator's laws are **cited, not re-proved**: its instances
(`Valloc.Instances`) say the TLSF model and the pool model meet them, and
nothing here opens a model or relates its byte semantics to the C subset's.
What this module adds is the bookkeeping between the two (which request goes
to which pool, which block lives at which address) and the facts a client
cites about a refusal:

* `refuse_pool`: a row refused had no spare row in its pool, and the heap
  could not supply the pool a chunk, even by growing (`Pool.alloc_none`);
* `refuse_heap`: an array refused did not fit the heap's regions, and the
  region source gave nothing or too little (`Heap.grow_none`).

So a refusal is the region source running dry, nothing else. Every container
law is stated for **any** allocator: a granted block is fresh by the store's
counter, and a refusal is `NULL`; which allocator runs decides only when a
refusal can happen.
-/

namespace Amcc.Alloc

open CSubset

universe u

/-- What an allocator with a state says to a request. -/
inductive Answer (S : Type u) where
  /-- Granted: the state once the block's identity is known. -/
  | grant  : (Nat → S) → Answer S
  /-- Refused, and the state the attempt left (a failed attempt to grow may
  still change it). -/
  | refuse : S → Answer S

/-- An allocator with a state: its initial state, its answer to a request,
and a free of a block (by the store's identity). -/
structure Machine (S : Type u) where
  init : S
  ask  : S → AllocReq → Answer S
  free : S → Nat → S

namespace Machine

variable {S : Type u} (M : Machine S)

/-- The state after a history (newest first). -/
def run (M : Machine S) : List AllocEv → S
  | [] => M.init
  | .alloc r b :: h =>
    match M.ask (run M h) r with
    | .grant k => k b
    | .refuse s => s
  | .refuse r :: h =>
    match M.ask (run M h) r with
    | .grant _ => run M h
    | .refuse s => s
  | .free b :: h => M.free (run M h) b

/-- Granted, at a state. -/
def granted (s : S) (r : AllocReq) : Bool :=
  match M.ask s r with
  | .grant _ => true
  | .refuse _ => false

/-- The allocator the C subset runs against: grant when the machine, in the
state the history leads to, grants. -/
def oracle : Alloc := ⟨fun h r => M.granted (M.run h) r⟩

theorem oracle_grant (h : List AllocEv) (r : AllocReq) :
    M.oracle.grant h r = M.granted (M.run h) r := rfl

end Machine

/-! ## The verified allocator as a machine -/

open Valloc

/-- A pool of the verified allocator, with its type and state packed, so a
program may have pools of several row sizes. -/
structure PoolBox (H : Type) [Heap H] where
  P    : Type
  inst : Pool P H
  st   : P

/-- Where a request goes: to pool `i` (a row size the program allocates
often), or to the heap with a byte size and an alignment. -/
inductive Route where
  | pool : Nat → Route
  | heap : Nat → Nat → Route

/-- Where a granted block lives: a row of pool `i` at an address, or a heap
block at an address. -/
inductive Place where
  | pool : Nat → Nat → Place
  | heap : Nat → Place

/-- The verified allocator's state: one heap, the pools that take their
chunks from it, and the place of every live block. -/
structure VState (H : Type) [Heap H] where
  heap  : H
  pools : List (PoolBox H)
  place : Nat → Option Place

variable {H : Type} [Heap H]

/-- Pool `i`'s allocation, on the state's heap. -/
def poolAlloc (bx : PoolBox H) (h : H) : Option Nat × PoolBox H × H :=
  let (o, p', h') := @Pool.alloc bx.P H _ bx.inst bx.st h
  (o, { bx with st := p' }, h')

/-- Pool `i`'s free. -/
def poolFree (bx : PoolBox H) (a : Nat) : PoolBox H :=
  { bx with st := @Pool.free bx.P H _ bx.inst bx.st a }

/-- **The verified allocator as a machine**, given how requests are routed:
a row to its pool (`Pool.alloc`, which may take a chunk from the heap, which
may grow), an array to the heap (`Heap.grow`); a free to wherever the block
lives (`Pool.free`, `Heap.free`). -/
def vmachine (route : AllocReq → Route) (init : VState H) : Machine (VState H) where
  init := init
  ask s r :=
    match route r with
    | .pool i =>
      match s.pools[i]? with
      | none => .refuse s
      | some bx =>
        match poolAlloc bx s.heap with
        | (some a, bx', h') =>
          .grant fun b => { heap := h', pools := s.pools.set i bx',
                            place := fun y => if y = b then some (.pool i a) else s.place y }
        | (none, bx', h') => .refuse { s with heap := h', pools := s.pools.set i bx' }
    | .heap n al =>
      match Heap.grow s.heap n al with
      | (some a, h') =>
        .grant fun b => { s with heap := h', place := fun y => if y = b then some (.heap a) else s.place y }
      | (none, h') => .refuse { s with heap := h' }
  free s b :=
    match s.place b with
    | some (.pool i a) =>
      match s.pools[i]? with
      | some bx => { s with pools := s.pools.set i (poolFree bx a), place := fun y => if y = b then none else s.place y }
      | none => s
    | some (.heap a) => { s with heap := Heap.free s.heap a, place := fun y => if y = b then none else s.place y }
    | none => s

/-- The C subset's allocator on the verified heap and pools. -/
def ofValloc (route : AllocReq → Route) (init : VState H) : CSubset.Alloc :=
  (vmachine route init).oracle

/-- **The routing `runtime/amcc_alloc.h` implements**: a row goes to the pool
for its byte size, an array of `n` elements to the heap with `n · size`
bytes; everything is aligned to 8, the largest alignment a generated struct
has. `size` is the C `sizeof` of a type and `rowSizes` the row sizes in the
order their pools are made (in the C, the order of their first requests). A
row size with no pool goes to the heap here; the C, past `AMCC_MAX_POOLS`
pools, refuses — both are a refusal-or-grant the container laws allow. -/
def routeBySize (size : Ty → Nat) (rowSizes : List Nat) (r : AllocReq) : Route :=
  match r.n with
  | none =>
    match rowSizes.idxOf? (size r.ty) with
    | some i => .pool i
    | none => .heap (size r.ty) 8
  | some n =>
    match r.ty with
    | .arr e _ => .heap (n * size e) 8
    | t => .heap (n * size t) 8

/-! ## What a refusal means -/

/-- **A refused row.** If the program's allocator refuses a request routed
to pool `i`, then, at the state the history leads to (heap well formed, pool
linked to it), that pool had no row to spare and the heap could not supply
it a chunk, even by growing: `Valloc.Pool.alloc_none`, cited. -/
theorem refuse_pool (route : AllocReq → Route) (init : VState H) (hist : List AllocEv)
    (r : AllocReq) {i : Nat} (hr : route r = .pool i) {bx : PoolBox H}
    (hb : ((vmachine route init).run hist).pools[i]? = some bx)
    (hwf : View.WF (Heap.view ((vmachine route init).run hist).heap))
    (hl : @Linked H _ (@Pool.view bx.P H _ bx.inst bx.st) ((vmachine route init).run hist).heap)
    (hno : (ofValloc route init).grant hist r = false) :
    @Pool.avail bx.P H _ bx.inst bx.st = 0 ∧
      ∃ h', Heap.grow ((vmachine route init).run hist).heap
        (@Pool.rows bx.P H _ bx.inst * @Pool.rowSize bx.P H _ bx.inst + 8)
        (@Pool.rowAlign bx.P H _ bx.inst) = (none, h') := by
  simp only [ofValloc, Machine.oracle_grant] at hno
  generalize (vmachine route init).run hist = s at hb hwf hl hno ⊢
  simp only [Machine.granted, vmachine, hr, hb, poolAlloc] at hno
  generalize hpa : @Pool.alloc bx.P H _ bx.inst bx.st s.heap = res at hno
  obtain ⟨o, p', h'⟩ := res
  cases o with
  | some a => simp at hno
  | none =>
    obtain ⟨hav, _, hg⟩ := @Pool.alloc_none bx.P H _ bx.inst _ _ _ _ hwf hl hpa
    exact ⟨hav, h', hg⟩

/-- **A refused array.** If the program's allocator refuses a request routed
to the heap, the heap's regions had no fit and the region source gave
nothing, or a region too small: `Valloc.Heap.grow_none`, cited. -/
theorem refuse_heap (route : AllocReq → Route) (init : VState H) (hist : List AllocEv)
    (r : AllocReq) {n al : Nat} (hr : route r = .heap n al)
    (hno : (ofValloc route init).grant hist r = false) :
    ∃ h', Heap.grow ((vmachine route init).run hist).heap n al = (none, h') ∧
      Heap.alloc ((vmachine route init).run hist).heap n al = none ∧
      (Heap.view h' = Heap.view ((vmachine route init).run hist).heap ∨
        ∃ g, g.size < Heap.growSize (H := H) n al ∧
          Heap.view h' = { Heap.view ((vmachine route init).run hist).heap with
            regions := g :: (Heap.view ((vmachine route init).run hist).heap).regions }) := by
  simp only [ofValloc, Machine.oracle_grant] at hno
  generalize (vmachine route init).run hist = s at hno ⊢
  simp only [Machine.granted, vmachine, hr] at hno
  generalize hg : Heap.grow s.heap n al = res at hno
  obtain ⟨o, h'⟩ := res
  cases o with
  | some a => simp at hno
  | none =>
    obtain ⟨ha, hv⟩ := Heap.grow_none _ _ _ _ hg
    exact ⟨h', rfl, ha, hv⟩

/-- **Alloc then free restores the verified heap's live blocks, pools, and placement.**
If request `r` is routed to the heap (`route r = .heap n al`) and granted from
history `hist` for a fresh block `b` (`place b = none`), then freeing `b`
immediately afterward removes exactly that block from the heap: live blocks,
pools, and block placement are identical to before the allocation (no block lost). -/
theorem vmachine_free_alloc_heap (route : AllocReq → Route) (init : VState H) (hist : List AllocEv)
    (r : AllocReq) {n al b : Nat} (hr : route r = .heap n al)
    (hgr : (ofValloc route init).grant hist r = true)
    (hpl : ((vmachine route init).run hist).place b = none) :
    let st0 := (vmachine route init).run hist
    let st1 := (vmachine route init).run (.free b :: .alloc r b :: hist)
    (Heap.view st1.heap).live = (Heap.view st0.heap).live ∧
      st1.pools = st0.pools ∧ st1.place = st0.place := by
  simp only [ofValloc, Machine.oracle_grant, Machine.granted, Machine.run] at hgr ⊢
  generalize (vmachine route init).run hist = st0 at hgr hpl ⊢
  simp only [vmachine, hr] at hgr ⊢
  generalize hgrow : Heap.grow st0.heap n al = res at hgr ⊢
  obtain ⟨o, h1⟩ := res
  cases o with
  | none => simp at hgr
  | some a =>
    simp only [↓reduceIte]
    obtain ⟨_, sz, rs, _, _, hview1⟩ := Heap.grow_some st0.heap n al a h1 hgrow
    have hmem : (⟨a, sz⟩ : Blk) ∈ (Heap.view h1).live := by rw [hview1]; simp
    have hfree := Heap.free_view h1 ⟨a, sz⟩ hmem
    refine ⟨?_, trivial, funext fun y => ?_⟩
    · rw [hfree, hview1]; simp
    · by_cases hy : y = b
      · subst hy; simp [hpl]
      · simp [hy]

end Amcc.Alloc
