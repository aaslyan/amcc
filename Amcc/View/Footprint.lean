import Amcc.View.ExactAlloc
import Amcc.View.IxStr

/-!
# Generic Store State, Footprint Frame, and Computable Preconditions (`Amcc.View.Footprint`)

Provides the schema-generic state carrier and footprint abstraction for
`Amcc.View.GStore`:

* `GState V`: abstract database `View.State V.np V.ni` plus allocator state
  `(al, ah, next)` (Option A — keeping allocator state out of `View.State`
  while making every `run` deterministic and trap-free).
* `GAbs V m st`: memory `m` represents `st.db` (`V.Abs m st.db`) and agrees
  with `(st.al, st.ah, st.next)`.
* `Slot V`, `SlotVal`, `read V`, `SameOutside V fp st st'`: slot-indexed
  footprint frame abstraction so adding a new container kind adds a slot case
  without changing any existing frame statement.
* `sameOutside_empty`: completeness (`SameOutside V (fun _ => False) st st' → st' = st`),
  enforcing that every field of `GState V` and `View.State V.np V.ni` is
  observed by some `Slot`.
* Computable `Bool` precondition helpers on `View.State V.np V.ni` (including
  `isOwnerB`, `notInIxB`, `notInAnyIxB`, `ownedIxsEmptyB`, `ownedTarysUnallocB`,
  `writeKeyOkB`, `fitB`, `okBoundB`, `ownerOfRow`) with soundness proofs under
  `V.Abs m db`.
-/

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.View
open Amcc.Gen.Tpool (rowP)

/-! ## 1. State, coupling, and well-formedness (`GState`, `GAbs`, `DbInv`, `GWf`) -/

/-- Generic store state for any AMCC schema view `V`: the pure abstract
database plus the allocator oracle, history, and fresh-block counter. -/
structure GState {p : Program} (V : VSch p) where
  db   : View.State V.np V.ni
  al   : CSubset.Alloc
  ah   : List CSubset.AllocEv
  next : Nat

/-- No array state lives on a non-owner: for every `(c, o)` not owned by any
live owner of `c` in `V.tarys`, `ary = []`, `ablk = none`, and `amax = 0`. -/
def AryEmpty {p : Program} (V : VSch p) (db : View.State V.np V.ni) : Prop :=
  ∀ c o, (∀ w, (c, w) ∈ V.tarys → ¬ V.OwnerK db w o) →
    db.ary c o = [] ∧ db.ablk c o = none ∧ db.amax c o = 0

/-- Coupling invariant: memory `m` represents `st.db`, agrees with `(st.al, st.ah, st.next)`,
and carries no array state on non-owners. -/
def GAbs {p : Program} (V : VSch p) (m : Mem) (st : GState V) : Prop :=
  V.Abs m st.db ∧ m.al = st.al ∧ m.ah = st.ah ∧ m.next = st.next ∧ AryEmpty V st.db

/-- Pure view-level database invariant (no memory, no allocator state):
* free lists and live lists are duplicate-free, mutually disjoint, and apart across pools;
* every index row is live in its element pool, appears in at most one owner's list per index,
  and non-owners hold empty lists;
* non-owners hold empty array state, unallocated arrays are empty with `amax = 0`,
  allocated arrays have `0 < amax`, and `ary.length ≤ amax`. -/
structure DbInv {p : Program} (V : VSch p) (db : View.State V.np V.ni) : Prop where
  poolOrd   : V.PoolOrd
  nodup     : (V.poolRows db db.free).Nodup
  poolEmpty : ∀ t o, ¬ V.OwnerK db (V.poolOwn t) o → db.live t o = [] ∧ db.free t o = []
  ixLive    : ∀ k o b, b ∈ db.ix k o → b ∈ V.allLive db (V.elem k)
  ixUniq    : ∀ k o o' b, b ∈ db.ix k o → b ∈ db.ix k o' → o = o'
  ixEmpty   : ∀ k o, ¬ V.Owner db k o → db.ix k o = []
  aryEmpty  : AryEmpty V db
  aryNoBlk  : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → db.ablk c o = none →
                db.ary c o = [] ∧ db.amax c o = 0
  aryPos    : ∀ c w, (c, w) ∈ V.tarys → ∀ o b, V.OwnerK db w o → db.ablk c o = some b → 0 < db.amax c o
  aryLe     : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → (db.ary c o).length ≤ db.amax c o

/-- Store-level well-formedness: `DbInv V st.db` plus every free or live row id
is strictly below `st.next`. -/
structure GWf {p : Program} (V : VSch p) (st : GState V) : Prop where
  dbInv  : DbInv V st.db
  ltNext : ∀ t o b, b ∈ st.db.free t o ∨ b ∈ st.db.live t o → b < st.next

/-- Well-formed generic store state (the state type used to instantiate `VLang.Store`). -/
abbrev WfState {p : Program} (V : VSch p) := { st : GState V // GWf V st }

/-- View projection of a well-formed store state. -/
def WfState.view {p : Program} {V : VSch p} (s : WfState V) : View.State V.np V.ni := s.1.db

/-- Every well-formed store state exposes `DbInv V (view s)` unconditionally. -/
theorem WfState.dbInv {p : Program} {V : VSch p} (s : WfState V) : DbInv V s.view := s.2.dbInv

/-- Coupling implies store well-formedness. -/
theorem gAbs_gWf {p : Program} {V : VSch p} {m : Mem} {st : GState V}
    (hord : V.PoolOrd) (hA : GAbs V m st) : GWf V st := by
  obtain ⟨⟨F, hAF⟩, -, -, hnx, hae⟩ := hA
  have hFeq : F = st.db.free := funext fun t => funext fun o => hAF.freeN t o
  have hnd : (V.poolRows st.db st.db.free).Nodup := by
    rw [← hFeq]; exact hAF.nodup
  have hpe : ∀ t o, ¬ V.OwnerK st.db (V.poolOwn t) o → st.db.live t o = [] ∧ st.db.free t o = [] := by
    intro t o hno
    have ⟨hf, hl⟩ := hAF.pempty t o hno
    rw [hAF.freeN t o] at hf
    exact ⟨hl, hf⟩
  refine ⟨⟨hord, hnd, hpe, hAF.live, hAF.uniq, hAF.empty, hae, ?_, hAF.apos, ?_⟩, ?_⟩
  · intro c w hcw o ho hnone
    have hr := hAF.ary c w hcw o ho
    have hmx0 : st.db.amax c o = 0 := hr.none hnone
    have hle := hr.le
    rw [hmx0] at hle
    exact ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle), hmx0⟩
  · intro c w hcw o ho
    exact (hAF.ary c w hcw o ho).le
  · intro t o b hb
    by_cases ho : V.OwnerK st.db (V.poolOwn t) o
    · rw [← hnx]
      have hmem : b ∈ F t o ++ st.db.live t o := by
        rw [hAF.freeN t o, List.mem_append]; exact hb
      exact (hAF.pool t o ho).lt b hmem
    · have ⟨hl0, hf0⟩ := hpe t o ho
      rcases hb with h1 | h2
      · rw [hf0] at h1; cases h1
      · rw [hl0] at h2; cases h2

/-! ## 2. Footprint abstraction (`Slot`, `SlotVal`, `read`, `SameOutside`) -/

/-- Addressable slots of `GState V`. Extending the store with a new container
kind adds a constructor here, to `SlotVal`, and to `read` without changing
`SameOutside` or any existing frame theorem. -/
inductive Slot {p : Program} (V : VSch p) where
  | pool   (t : Fin V.np) (o : Obj)
  | val    (o : Obj) (f : Ident)
  | sval   (o : Obj) (f : Ident)
  | ix     (k : Fin V.ni) (o : Obj)
  | ary    (c : FieldCtx) (o : Obj)
  | alloc
  | oracle

/-- Value observed at a `Slot`. -/
inductive SlotVal where
  | pool   (live free : List Nat)
  | val    (v : Value)
  | sval   (v : List UInt8)
  | ix     (rows : List Nat) (cap : Nat) (blk : Option Nat)
  | ary    (rows : List Tary.Row) (blk : Option Nat) (max : Nat)
  | alloc  (ah : List CSubset.AllocEv) (next : Nat)
  | oracle (al : CSubset.Alloc)

/-- Read the current value of a slot from `GState V`. -/
def read {p : Program} (V : VSch p) : Slot V → GState V → SlotVal
  | .pool t o, st => .pool (st.db.live t o) (st.db.free t o)
  | .val o f,  st => .val (st.db.val o f)
  | .sval o f, st => .sval (st.db.sval o f)
  | .ix k o,   st => .ix (st.db.ix k o) (st.db.cap k o) (st.db.iblk k o)
  | .ary c o,  st => .ary (st.db.ary c o) (st.db.ablk c o) (st.db.amax c o)
  | .alloc,    st => .alloc st.ah st.next
  | .oracle,   st => .oracle st.al

/-- `st'` agrees with `st` on every slot outside the footprint `fp`. -/
def SameOutside {p : Program} (V : VSch p) (fp : Slot V → Prop) (st st' : GState V) : Prop :=
  ∀ sl, ¬ fp sl → read V sl st' = read V sl st

/-! ### Completeness and algebraic laws for `SameOutside` -/

section SameOutsideLaws

variable {p : Program} {V : VSch p}

/-- **Completeness of `Slot`**: if two states agree outside the empty footprint,
they are equal. Guarantees no field of `View.State` or `GState` lacks a slot. -/
theorem sameOutside_empty {st st' : GState V}
    (h : SameOutside V (fun _ => False) st st') : st' = st := by
  cases st with
  | mk db al ah next =>
    cases st' with
    | mk db' al' ah' next' =>
      cases db with
      | mk live free val sval ix cap iblk ary ablk amax =>
        cases db' with
        | mk live' free' val' sval' ix' cap' iblk' ary' ablk' amax' =>
          have hpool : ∀ t o, live' t o = live t o ∧ free' t o = free t o := fun t o => by
            have := h (.pool t o) id
            simp only [read, SlotVal.pool.injEq] at this
            exact this
          have hval : ∀ o f, val' o f = val o f := fun o f => by
            have := h (.val o f) id
            simp only [read, SlotVal.val.injEq] at this
            exact this
          have hsval : ∀ o f, sval' o f = sval o f := fun o f => by
            have := h (.sval o f) id
            simp only [read, SlotVal.sval.injEq] at this
            exact this
          have hix : ∀ k o, ix' k o = ix k o ∧ cap' k o = cap k o ∧ iblk' k o = iblk k o := fun k o => by
            have := h (.ix k o) id
            simp only [read, SlotVal.ix.injEq] at this
            exact this
          have hary : ∀ c o, ary' c o = ary c o ∧ ablk' c o = ablk c o ∧ amax' c o = amax c o := fun c o => by
            have := h (.ary c o) id
            simp only [read, SlotVal.ary.injEq] at this
            exact this
          have halloc : ah' = ah ∧ next' = next := by
            have := h .alloc id
            simp only [read, SlotVal.alloc.injEq] at this
            exact this
          have horacle : al' = al := by
            have := h .oracle id
            simp only [read, SlotVal.oracle.injEq] at this
            exact this
          have hlive : live' = live := funext fun t => funext fun o => (hpool t o).1
          have hfree : free' = free := funext fun t => funext fun o => (hpool t o).2
          have hvalF : val' = val := funext fun o => funext fun f => hval o f
          have hsvalF : sval' = sval := funext fun o => funext fun f => hsval o f
          have hixF  : ix' = ix := funext fun k => funext fun o => (hix k o).1
          have hcapF : cap' = cap := funext fun k => funext fun o => (hix k o).2.1
          have hiblF : iblk' = iblk := funext fun k => funext fun o => (hix k o).2.2
          have haryF : ary' = ary := funext fun c => funext fun o => (hary c o).1
          have hablF : ablk' = ablk := funext fun c => funext fun o => (hary c o).2.1
          have hamaF : amax' = amax := funext fun c => funext fun o => (hary c o).2.2
          subst hlive hfree hvalF hsvalF hixF hcapF hiblF haryF hablF hamaF horacle
          obtain ⟨rfl, rfl⟩ := halloc
          rfl

theorem SameOutside.refl (fp : Slot V → Prop) (st : GState V) :
    SameOutside V fp st st := fun _ _ => rfl

theorem SameOutside.symm {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') : SameOutside V fp st' st :=
  fun sl hsl => (h sl hsl).symm

theorem SameOutside.trans {fp : Slot V → Prop} {s1 s2 s3 : GState V}
    (h1 : SameOutside V fp s1 s2) (h2 : SameOutside V fp s2 s3) :
    SameOutside V fp s1 s3 :=
  fun sl hsl => (h2 sl hsl).trans (h1 sl hsl)

theorem SameOutside.mono {fp fp' : Slot V → Prop} {st st' : GState V}
    (hsub : ∀ sl, fp sl → fp' sl) (h : SameOutside V fp st st') :
    SameOutside V fp' st st' :=
  fun sl hsl => h sl (fun hf => hsl (hsub sl hf))

/-- Sequential composition of two steps combines their footprints by union. -/
theorem SameOutside.union_trans {fp1 fp2 : Slot V → Prop} {s1 s2 s3 : GState V}
    (h1 : SameOutside V fp1 s1 s2) (h2 : SameOutside V fp2 s2 s3) :
    SameOutside V (fun sl => fp1 sl ∨ fp2 sl) s1 s3 :=
  fun sl hsl =>
    (h2 sl (fun h => hsl (Or.inr h))).trans (h1 sl (fun h => hsl (Or.inl h)))

/-! ### Field projections from `SameOutside` -/

theorem SameOutside.live {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {t : Fin V.np} {o : Obj} (hn : ¬ fp (.pool t o)) :
    st'.db.live t o = st.db.live t o := by
  have := h (.pool t o) hn; simp only [read, SlotVal.pool.injEq] at this; exact this.1

theorem SameOutside.free {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {t : Fin V.np} {o : Obj} (hn : ¬ fp (.pool t o)) :
    st'.db.free t o = st.db.free t o := by
  have := h (.pool t o) hn; simp only [read, SlotVal.pool.injEq] at this; exact this.2

theorem SameOutside.val {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {o : Obj} {f : Ident} (hn : ¬ fp (.val o f)) :
    st'.db.val o f = st.db.val o f := by
  have := h (.val o f) hn; simp only [read, SlotVal.val.injEq] at this; exact this

theorem SameOutside.sval {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {o : Obj} {f : Ident} (hn : ¬ fp (.sval o f)) :
    st'.db.sval o f = st.db.sval o f := by
  have := h (.sval o f) hn; simp only [read, SlotVal.sval.injEq] at this; exact this

theorem SameOutside.ix {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {k : Fin V.ni} {o : Obj} (hn : ¬ fp (.ix k o)) :
    st'.db.ix k o = st.db.ix k o := by
  have := h (.ix k o) hn; simp only [read, SlotVal.ix.injEq] at this; exact this.1

theorem SameOutside.cap {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {k : Fin V.ni} {o : Obj} (hn : ¬ fp (.ix k o)) :
    st'.db.cap k o = st.db.cap k o := by
  have := h (.ix k o) hn; simp only [read, SlotVal.ix.injEq] at this; exact this.2.1

theorem SameOutside.iblk {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {k : Fin V.ni} {o : Obj} (hn : ¬ fp (.ix k o)) :
    st'.db.iblk k o = st.db.iblk k o := by
  have := h (.ix k o) hn; simp only [read, SlotVal.ix.injEq] at this; exact this.2.2

theorem SameOutside.ary {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {c : FieldCtx} {o : Obj} (hn : ¬ fp (.ary c o)) :
    st'.db.ary c o = st.db.ary c o := by
  have := h (.ary c o) hn; simp only [read, SlotVal.ary.injEq] at this; exact this.1

theorem SameOutside.ablk {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {c : FieldCtx} {o : Obj} (hn : ¬ fp (.ary c o)) :
    st'.db.ablk c o = st.db.ablk c o := by
  have := h (.ary c o) hn; simp only [read, SlotVal.ary.injEq] at this; exact this.2.1

theorem SameOutside.amax {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {c : FieldCtx} {o : Obj} (hn : ¬ fp (.ary c o)) :
    st'.db.amax c o = st.db.amax c o := by
  have := h (.ary c o) hn; simp only [read, SlotVal.ary.injEq] at this; exact this.2.2

theorem SameOutside.ah {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') (hn : ¬ fp .alloc) :
    st'.ah = st.ah := by
  have := h .alloc hn; simp only [read, SlotVal.alloc.injEq] at this; exact this.1

theorem SameOutside.next {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') (hn : ¬ fp .alloc) :
    st'.next = st.next := by
  have := h .alloc hn; simp only [read, SlotVal.alloc.injEq] at this; exact this.2

theorem SameOutside.al {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') (hn : ¬ fp .oracle) :
    st'.al = st.al := by
  have := h .oracle hn; simp only [read, SlotVal.oracle.injEq] at this; exact this

end SameOutsideLaws

/-! ## 3. Computable `Bool` precondition helpers on `View.State` -/

section PreHelpers

variable {p : Program} (V : VSch p)

/-- Finite list of live owners of kind `w` in `db`. -/
abbrev ownersOf (db : View.State V.np V.ni) (w : Own V.np) : List Obj :=
  V.ownersOf db w

theorem mem_ownersOf_iff (db : View.State V.np V.ni) (w : Own V.np) (o : Obj) :
    o ∈ ownersOf V db w ↔ V.OwnerK db w o :=
  V.mem_ownersOf_iff' db w o

theorem owner_eq_ownerK (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) :
    V.Owner db k o ↔ V.OwnerK db (V.own k) o := by
  unfold VSch.Owner VSch.OwnerK; rfl

theorem mem_ownersOf_ix_iff (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) :
    o ∈ ownersOf V db (V.own k) ↔ V.Owner db k o :=
  (mem_ownersOf_iff V db (V.own k) o).trans (owner_eq_ownerK V db k o).symm

/-- Computable decision of `V.OwnerK db w o`. -/
def isOwnerB (db : View.State V.np V.ni) : Own V.np → Obj → Bool
  | .root,        o                       => decide (o = .glob V.g)
  | .rootInl f n, .inl (.glob g) f' i     => decide (g = V.g) && decide (f' = f) && decide (i < n)
  | .rootSub f fs, o                      => decide (o = .sub (.glob V.g) f fs)
  | .rows t,      .row b                  => (V.allLive db t).contains b
  | .inl t f n,   .inl (.blk b) f' i      => (V.allLive db t).contains b && decide (f' = f) && decide (i < n)
  | .sub t f fs,  .sub (.blk b) f' fs'    => (V.allLive db t).contains b && decide (f' = f) && decide (fs' = fs)
  | _,            _                       => false

theorem isOwnerB_iff (db : View.State V.np V.ni) (w : Own V.np) (o : Obj) :
    isOwnerB V db w o = true ↔ V.OwnerK db w o := by
  cases w with
  | root => simp [isOwnerB, VSch.OwnerK]
  | rootInl f n =>
    cases o with
    | inl r f' i =>
      cases r with
      | glob g =>
        simp only [isOwnerB, VSch.OwnerK, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
        · rintro ⟨i', hi', h⟩; cases h; exact ⟨⟨rfl, rfl⟩, hi'⟩
      | blk _ | ro _ => simp [isOwnerB, VSch.OwnerK]
    | row _ | glob _ | sub _ _ _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]
  | rootSub f fs => simp [isOwnerB, VSch.OwnerK]
  | rows t =>
    cases o with
    | row b => simp [isOwnerB, VSch.OwnerK, List.contains_eq_mem]
    | glob _ | inl _ _ _ | sub _ _ _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]
  | inl t f n =>
    cases o with
    | inl r f' i =>
      cases r with
      | blk b =>
        simp only [isOwnerB, VSch.OwnerK, Bool.and_eq_true, List.contains_eq_mem,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hb, rfl⟩, hi⟩; exact ⟨b, hb, i, hi, rfl⟩
        · rintro ⟨b', hb', i', hi', h⟩; cases h; exact ⟨⟨hb', rfl⟩, hi'⟩
      | glob _ | ro _ => simp [isOwnerB, VSch.OwnerK]
    | row _ | glob _ | sub _ _ _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]
  | sub t f fs =>
    cases o with
    | sub r f' fs' =>
      cases r with
      | blk b =>
        simp only [isOwnerB, VSch.OwnerK, Bool.and_eq_true, List.contains_eq_mem,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩
        · rintro ⟨b', hb', h⟩; cases h; exact ⟨⟨hb', rfl⟩, rfl⟩
      | glob _ | ro _ => simp [isOwnerB, VSch.OwnerK]
    | row _ | glob _ | inl _ _ _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]

theorem isOwnerB_ix_iff (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) :
    isOwnerB V db (V.own k) o = true ↔ V.Owner db k o :=
  (isOwnerB_iff V db (V.own k) o).trans (owner_eq_ownerK V db k o).symm

/-- Computable check that row `b` is in no instance of index `k`. -/
def notInIxB (db : View.State V.np V.ni) (k : Fin V.ni) (b : Nat) : Bool :=
  (ownersOf V db (V.own k)).all fun o => !(db.ix k o).contains b

theorem notInIxB_sound {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {k : Fin V.ni} {b : Nat}
    (h : notInIxB V db k b = true) : ∀ o, b ∉ db.ix k o := by
  obtain ⟨F, hAF⟩ := hA
  intro o
  by_cases ho : V.Owner db k o
  · have hmem : o ∈ ownersOf V db (V.own k) := (mem_ownersOf_ix_iff V db k o).mpr ho
    simp only [notInIxB, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact h o hmem
  · rw [hAF.empty k o ho]; simp

/-- Computable check that row `b` is in no index at all. -/
def notInAnyIxB (db : View.State V.np V.ni) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k => notInIxB V db k b

theorem notInAnyIxB_sound {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {b : Nat}
    (h : notInAnyIxB V db b = true) : ∀ k o, b ∉ db.ix k o := by
  simp only [notInAnyIxB, List.all_eq_true, List.mem_finRange, forall_const] at h
  intro k
  exact notInIxB_sound V hA (h k)

/-- The objects owned by row `b` of pool `t` for owner kind `w`. -/
def ownedObjsOfRow (t : Fin V.np) (b : Nat) : Own V.np → List Obj
  | .root | .rootInl _ _ | .rootSub _ _ => []
  | .rows t'     => if t' == t then [.row b] else []
  | .inl t' f n  => if t' == t then (List.range n).map fun i => .inl (.blk b) f i else []
  | .sub t' f fs => if t' == t then [.sub (.blk b) f fs] else []

theorem ownedObjsOfRow_iff {m : Mem} {db : View.State V.np V.ni}
    (hord : V.PoolOrd) (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t)
    (w : Own V.np) (o : Obj) :
    o ∈ ownedObjsOfRow V t b w ↔ V.OwnerK db w o ∧ OfRow b o := by
  obtain ⟨F, hAF⟩ := hA
  cases w with
  | root =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨rfl, hof⟩
    exact hof
  | rootInl _ _ =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨⟨_, _, rfl⟩, hof⟩
    exact hof
  | rootSub _ _ =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨rfl, hof⟩
    exact hof
  | rows t' =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro h
      split at h
      · rename_i heq
        have ht : t' = t := eq_of_beq heq
        subst ht
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨⟨b, hb, rfl⟩, rfl⟩
      · simp at h
    · rintro ⟨⟨b', hb', rfl⟩, hof⟩
      have hbb : b' = b := hof
      subst hbb
      have ht : t' = t := V.live_apart hord hAF.nodup hAF.pempty hb' hb
      subst ht
      simp
  | inl t' f n =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro h
      split at h
      · rename_i heq
        have ht : t' = t := eq_of_beq heq
        subst ht
        simp only [List.mem_map, List.mem_range] at h
        obtain ⟨i, hi, rfl⟩ := h
        exact ⟨⟨b, hb, i, hi, rfl⟩, rfl⟩
      · simp at h
    · rintro ⟨⟨b', hb', i, hi, rfl⟩, hof⟩
      have hbb : b' = b := hof
      subst hbb
      have ht : t' = t := V.live_apart hord hAF.nodup hAF.pempty hb' hb
      subst ht
      simp only [beq_self_eq_true, if_true, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
  | sub t' f fs =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro h
      split at h
      · rename_i heq
        have ht : t' = t := eq_of_beq heq
        subst ht
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨⟨b, hb, rfl⟩, rfl⟩
      · simp at h
    · rintro ⟨⟨b', hb', rfl⟩, hof⟩
      have hbb : b' = b := hof
      subst hbb
      have ht : t' = t := V.live_apart hord hAF.nodup hAF.pempty hb' hb
      subst ht
      simp

/-- Computable check that every index instance owned by row `b` (or its inline
elements) is empty. -/
def ownedIxsEmptyB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k =>
    (ownedObjsOfRow V t b (V.own k)).all fun o => (db.ix k o).isEmpty

theorem ownedIxsEmptyB_sound {m : Mem} {db : View.State V.np V.ni}
    (hord : V.PoolOrd) (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t)
    (h : ownedIxsEmptyB V db t b = true) :
    ∀ k o, OfRow b o → db.ix k o = [] := by
  obtain ⟨F, hAF⟩ := hA
  simp only [ownedIxsEmptyB, List.all_eq_true, List.mem_finRange, forall_const,
    List.isEmpty_iff] at h
  intro k o hof
  by_cases ho : V.Owner db k o
  · have hmem : o ∈ ownedObjsOfRow V t b (V.own k) :=
      (ownedObjsOfRow_iff V hord ⟨F, hAF⟩ hb (V.own k) o).mpr ⟨(owner_eq_ownerK V db k o).mp ho, hof⟩
    exact h k o hmem
  · exact hAF.empty k o ho

/-- Computable check that every index instance owned by row `b` (or its inline
elements / embedded structs) has no allocated buffer (`iblk = none`). Required by
`poolDelete`, since generated `Tpool.Delete` does not free index backing buffers. -/
def ownedIxsUnallocB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k =>
    (ownedObjsOfRow V t b (V.own k)).all fun o => (db.iblk k o).isNone

theorem ownedIxsUnallocB_sound {m : Mem} {db : View.State V.np V.ni}
    (hord : V.PoolOrd) (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t)
    (h : ownedIxsUnallocB V db t b = true) :
    ∀ k o, V.Owner db k o → OfRow b o → db.iblk k o = none := by
  simp only [ownedIxsUnallocB, List.all_eq_true, List.mem_finRange, forall_const,
    Option.isNone_iff_eq_none] at h
  intro k o ho hof
  exact h k o ((ownedObjsOfRow_iff V hord hA hb (V.own k) o).mpr
    ⟨(owner_eq_ownerK V db k o).mp ho, hof⟩)

/-- Computable check that every `Tary` owned by row `b` (or its inline elements)
has no allocated block (`ablk = none`). Required by `poolDelete`, since
generated `Tpool.Delete` does not free `Tary` blocks. -/
def ownedTarysUnallocB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  V.tarys.all fun cw =>
    (ownedObjsOfRow V t b cw.2).all fun o => (db.ablk cw.1 o).isNone

theorem ownedTarysUnallocB_sound {m : Mem} {db : View.State V.np V.ni}
    (hord : V.PoolOrd) (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t)
    (h : ownedTarysUnallocB V db t b = true) :
    ∀ c w o, (c, w) ∈ V.tarys → V.OwnerK db w o → OfRow b o → db.ablk c o = none := by
  simp only [ownedTarysUnallocB, List.all_eq_true, Option.isNone_iff_eq_none] at h
  intro c w o hcw ho hof
  exact h (c, w) hcw o ((ownedObjsOfRow_iff V hord hA hb w o).mpr ⟨ho, hof⟩)

/-- Computable check that every pool owned by row `b` (or its inline elements)
has empty live and free lists. Required by `poolDelete`, since generated
`Tpool.Delete` does not free child-pool free lists and preserves `DbInv.poolEmpty`. -/
def ownedPoolsEmptyB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  (List.finRange V.np).all fun t' =>
    (ownedObjsOfRow V t b (V.poolOwn t')).all fun o =>
      (db.live t' o).isEmpty && (db.free t' o).isEmpty

theorem ownedPoolsEmptyB_sound {m : Mem} {db : View.State V.np V.ni}
    (hord : V.PoolOrd) (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t)
    (h : ownedPoolsEmptyB V db t b = true) :
    ∀ t' o, OfRow b o → db.live t' o = [] ∧ db.free t' o = [] := by
  obtain ⟨F, hAF⟩ := hA
  simp only [ownedPoolsEmptyB, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, List.isEmpty_iff] at h
  intro t' o hof
  by_cases ho : V.OwnerK db (V.poolOwn t') o
  · exact h t' o ((ownedObjsOfRow_iff V hord ⟨F, hAF⟩ hb (V.poolOwn t') o).mpr ⟨ho, hof⟩)
  · have ⟨hf, hl⟩ := hAF.pempty t' o ho
    rw [hAF.freeN t' o] at hf
    exact ⟨hl, hf⟩

/-- Computable check that row `b` is outside every index whose row-read set
contains `f` (allowing `f` to be updated as a key field). -/
def writeKeyOkB (db : View.State V.np V.ni) (f : Ident) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k =>
    !(V.ix k).rn.contains f || notInIxB V db k b

theorem writeKeyOkB_sound {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {f : Ident} {b : Nat}
    (h : writeKeyOkB V db f b = true) :
    ∀ k, f ∈ (V.ix k).rn → ∀ o, b ∉ db.ix k o := by
  simp only [writeKeyOkB, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  intro k hf
  rcases h k with hnot | hok
  · exact absurd hf hnot
  · exact notInIxB_sound V hA hok

/-- Static check that `g` is, for every index that reads it, a key of scalar
type `st` (generalizing `V.keyWriteB` from `u64` to any integer `ScalarTy`). -/
def keyWriteScalarB (st : ScalarTy) (g : Ident) : Bool :=
  (List.finRange V.ni).all fun k =>
    !(V.ix k).on.contains g &&
      (!(V.ix k).rn.contains g || (V.keyF k == some g && (V.ix k).kT == some (g, st)))

/-- Per-pool static check that `g` is, for every index over pool `t` that reads it,
a key of scalar type `st`. Allows different pools to share a key field name with
different scalar widths (e.g., `Partition.id : u32` and `Order.id : u64`). -/
def keyWriteScalarAtB (t : Fin V.np) (st : ScalarTy) (g : Ident) : Bool :=
  (List.finRange V.ni).all fun k =>
    !(V.ix k).on.contains g &&
      (V.elem k != t || !(V.ix k).rn.contains g ||
        (V.keyF k == some g && (V.ix k).kT == some (g, st)))

/-- Encode a `Nat` as a `ScalarTy` value (`bool` encodes `0 ↦ false`, nonzero `↦ true`). -/
def encScalarNat : ScalarTy → Nat → Value
  | .u8,   n => .u8 (UInt8.ofNat n)
  | .u32,  n => .u32 (UInt32.ofNat n)
  | .u64,  n => .u64 (UInt64.ofNat n)
  | .bool, n => .bool (n != 0)

/-- Computable range check for an integer scalar field value. -/
def fitsScalarB : ScalarTy → Nat → Bool
  | .u8,   n => decide (n < 2 ^ 8)
  | .u32,  n => decide (n < 2 ^ 32)
  | .u64,  n => decide (n < 2 ^ 64)
  | .bool, n => decide (n < 2)

theorem decKey_eq_natOfV {kt : ScalarTy} {v : Value} {n : Nat}
    (h : RbtreeC.decKey kt (some v) = some n) : n = natOfV v := by
  cases kt <;> cases v <;> simp [RbtreeC.decKey] at h <;> exact h.symm

theorem decKey_encScalarNat {st : ScalarTy} (hne : st ≠ .bool) (n : Nat) :
    RbtreeC.decKey st (some (encScalarNat st n)) = some (natOfV (encScalarNat st n)) := by
  cases st with
  | u8   => rfl
  | u32  => rfl
  | u64  => rfl
  | bool => exact absurd rfl hne

/-- Writing an integer scalar key (`u8`, `u32`, or `u64`) of a row outside every
index that reads it satisfies `V.WriteOk`. -/
theorem writeOk_of_scalar {st : ScalarTy} (hne : st ≠ .bool) {g : Ident}
    (hst : keyWriteScalarB V st g = true) (hkn : ∀ k v, V.keyN k v = natOfV v)
    {db : View.State V.np V.ni} {b : Nat}
    (hmem : ∀ k, g ∈ (V.ix k).rn → ∀ o, b ∉ db.ix k o) (n : Nat) :
    V.WriteOk db (.row b) g (encScalarNat st n) := by
  intro k
  simp only [keyWriteScalarB, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    Bool.or_eq_true, beq_iff_eq] at hst
  obtain ⟨h1, h2⟩ := hst k
  refine ⟨h1, fun hg b' e _ => ?_⟩
  cases e
  rcases h2 with h2 | ⟨hk, hkt⟩
  · exact absurd hg h2
  · refine ⟨hmem k hg, hk, ?_⟩
    rw [hkn]
    exact (V.ix k).kOk_of g st _ hkt (decKey_encScalarNat hne n)

/-- Writing an integer scalar key (`u8`, `u32`, or `u64`) of a live row in pool `t`
outside every index that reads it satisfies `V.WriteOk`, checking `kT` only against
indexes whose element pool is `t`. -/
theorem writeOk_of_scalarAt {m : Mem} {db : View.State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (hN : V.NamesOk) (hA : V.AbsF m db F) {t : Fin V.np} {st : ScalarTy} (hne : st ≠ .bool)
    {g : Ident} (hst : keyWriteScalarAtB V t st g = true) (hkn : ∀ k v, V.keyN k v = natOfV v)
    {b : Nat} (hbt : b ∈ V.allLive db t)
    (hmem : ∀ k, g ∈ (V.ix k).rn → ∀ o, b ∉ db.ix k o) (n : Nat) :
    V.WriteOk db (.row b) g (encScalarNat st n) := by
  intro k
  simp only [keyWriteScalarAtB, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hst
  obtain ⟨h1, h2⟩ := hst k
  refine ⟨h1, fun hg b' e hbk => ?_⟩
  cases e
  have het : V.elem k = t := V.live_apart hN.poolOrd hA.nodup hA.pempty hbk hbt
  rcases h2 with (h2 | h2) | ⟨hk, hkt⟩
  · exact absurd het h2
  · exact absurd hg h2
  · refine ⟨hmem k hg, hk, ?_⟩
    rw [hkn]
    exact (V.ix k).kOk_of g st _ hkt (decKey_encScalarNat hne n)

/-- Computable `Fit` predicate on `View.State V.np V.ni`.
- For `Llist`, `Rbtree`, `ThashNu`, `Bheap` (`uniqKey = none ∧ getChk = false`):
  returns `true` unconditionally.
- For key-unique hash indexes (`Thash`, `Ohash`): checks that no row currently
  in `db.ix k o` shares the scalar or string key of `b`.
- For singleton `Ptr` indexes (`getChk = true`): checks `db.ix k o = [] ∨ db.ix k o = [b]`. -/
def fitB (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) (b : Nat) : Bool :=
  let sp := V.spec db k
  if sp.uniqKey.isNone && !sp.getChk then true
  else if sp.uniqKey.isSome then
    match (V.ix k).strKey with
    | some kf => (db.ix k o).all fun r => db.sval (.row r) kf != db.sval (.row b) kf
    | none    => (db.ix k o).all fun r => V.key db k (rowP r) != V.key db k (rowP b)
  else
    (db.ix k o).isEmpty || db.ix k o == [b]

/-- Soundness contract of `fitB` for index `k`: under `V.Abs m db`, `fitB = true`
implies `(V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b)`. -/
def FitSound (k : Fin V.ni) : Prop :=
  ∀ {m : Mem} {db : View.State V.np V.ni} {o : Obj} {b : Nat},
    V.Abs m db → V.Owner db k o → b ∈ V.allLive db (V.elem k) →
    (∀ o', b ∉ db.ix k o') → fitB V db k o b = true →
    (V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b)

/-- For any index with `uniqKey = none` and `getChk = false` (`Llist`, `Rbtree`,
`ThashNu`, `Bheap`), `fitB` is identically `true`. -/
theorem fitB_triv_eq_true (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) (b : Nat)
    (hu : (V.spec db k).uniqKey = none) (hg : (V.spec db k).getChk = false) :
    fitB V db k o b = true := by
  simp [fitB, hu, hg]

/-- Universal `fitB` soundness for any index with `uniqKey = none` and
`getChk = false` (`Llist`, `Rbtree`, `ThashNu`, `Bheap`). -/
theorem fitSound_of_triv {k : Fin V.ni}
    (hu : ∀ db, (V.spec db k).uniqKey = none)
    (hg : ∀ db, (V.spec db k).getChk = false) :
    FitSound V k := fun _ _ _ _ _ => (V.spec _ k).fitTriv (hu _) (hg _)

/-- Helper: key-uniqueness `fitB` soundness for any unique-key scalar hash index
(`Thash` or `Ohash`) whose `Fit` is `∀ r ∈ v, decKey kt (rdP m r kf) ≠ decKey kt (rdP m q kf)`. -/
theorem fitSound_of_uniqKey {k : Fin V.ni} {kf : Ident} {kt : ScalarTy}
    (hstr : (V.ix k).strKey = none)
    (hkf : V.keyF k = some kf)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hval : kf ∈ V.rowVals (V.elem k))
    (hu : ∀ db, (V.spec db k).uniqKey = some kf)
    (hfit_iff : ∀ m db o b,
      (V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b) ↔
        ∀ r ∈ (db.ix k o).map rowP,
          RbtreeC.decKey kt (rdP m r kf) ≠ RbtreeC.decKey kt (rdP m (rowP b) kf))
    (hready_key : ∀ m db b, (V.ix k).RReady (V.key db k) m (rowP b) →
      (RbtreeC.decKey kt (rdP m (rowP b) kf)).isSome) :
    FitSound V k := by
  intro m db o b hA _ hb hnot hfb
  obtain ⟨F, hAF⟩ := hA
  have hfitList : ∀ r ∈ db.ix k o, V.key db k (rowP r) ≠ V.key db k (rowP b) := by
    simp only [fitB, hu db, hstr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false,
      Option.isSome_some, if_true, List.all_eq_true, bne_iff_ne] at hfb
    exact hfb
  rw [hfit_iff]
  intro r hr heq
  obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hr
  have hrLive : rb ∈ V.allLive db (V.elem k) := hAF.live k o rb hrb
  have hrRd : rdP m (rowP rb) kf = some (db.val (.row rb) kf) :=
    hAF.val (.row rb) kf ⟨V.elem k, hrLive, hval⟩
  have hbRd : rdP m (rowP b) kf = some (db.val (.row b) kf) :=
    hAF.val (.row b) kf ⟨V.elem k, hb, hval⟩
  have hbSome := hready_key m db b (hAF.ready k b hb hnot)
  obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hbSome
  rw [hbRd] at hkb
  have hrEq : RbtreeC.decKey kt (some (db.val (.row rb) kf)) = some kb := by
    rw [← hrRd, heq, hbRd]; exact hkb
  have hkr := decKey_eq_natOfV hrEq
  have hkb' := decKey_eq_natOfV hkb
  have hkeyEq : V.key db k (rowP rb) = V.key db k (rowP b) := by
    simp only [VSch.key, hkf, hkn, Obj.ofPath_rowP, ← hkr, hkb']
  exact hfitList rb hrb hkeyEq

/-- Helper: key-uniqueness `fitB` soundness for any unique string-keyed `Thash`
whose `Fit` is `∀ r ∈ v, ThashStr.strGet kf m r ≠ ThashStr.strGet kf m q`. -/
theorem fitSound_of_strKey {k : Fin V.ni} {kf : Ident} {N : Nat}
    (hstr : (V.ix k).strKey = some kf)
    (hsf : (kf, N) ∈ V.strFlds (V.elem k))
    (hu : ∀ db, (V.spec db k).uniqKey = some kf)
    (hfit_iff : ∀ m db o b,
      (V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b) ↔
        ∀ r ∈ (db.ix k o).map rowP,
          ThashStr.strGet kf m r ≠ ThashStr.strGet kf m (rowP b)) :
    FitSound V k := by
  intro m db o b hA _ hb _ hfb
  obtain ⟨F, hAF⟩ := hA
  have hfitList : ∀ r ∈ db.ix k o, db.sval (.row r) kf ≠ db.sval (.row b) kf := by
    simp only [fitB, hu db, hstr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false,
      Option.isSome_some, if_true, List.all_eq_true, bne_iff_ne] at hfb
    exact hfb
  rw [hfit_iff]
  intro r hr heq
  obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hr
  have hrLive : rb ∈ V.allLive db (V.elem k) := hAF.live k o rb hrb
  have hgr : ThashStr.strGet kf m (rowP rb) = some (db.sval (.row rb) kf) :=
    strGet_of_smallstr_rep (hAF.sval (V.elem k) rb hrLive kf N hsf)
  have hgb : ThashStr.strGet kf m (rowP b) = some (db.sval (.row b) kf) :=
    strGet_of_smallstr_rep (hAF.sval (V.elem k) b hb kf N hsf)
  rw [hgr, hgb] at heq
  exact hfitList rb hrb (Option.some.inj heq)

/-- Computable insert size & room bound check for index `k` at owner `o`. -/
def okBoundB (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) : Bool :=
  decide ((db.ix k o).length + 3 < 2 ^ 29) &&
    ((V.ix k).noGrow || decide ((db.ix k o).length + 1 ≤ db.cap k o))

theorem okBoundB_sound {db : View.State V.np V.ni} {k : Fin V.ni} {o : Obj}
    (h : okBoundB V db k o = true) :
    (db.ix k o).length + 3 < 2 ^ 29 ∧
    (V.ix k).okBound (db.ix k o).length ∧
    ((V.ix k).noGrow = false → (db.ix k o).length + 1 ≤ db.cap k o) := by
  simp only [okBoundB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  refine ⟨h.1, (V.ix k).okBound_of_lt29 _ h.1, fun hng => ?_⟩
  rcases h.2 with h1 | h2
  · rw [hng] at h1; cases h1
  · exact h2

/-- Computable check that some owner of index `k` currently contains row `b`. -/
def inIxB (db : View.State V.np V.ni) (k : Fin V.ni) (b : Nat) : Bool :=
  (ownersOf V db (V.own k)).any fun o => (db.ix k o).contains b

/-- Deterministically find the unique owner of index `k` whose list contains `b`. -/
def ownerOfRow (db : View.State V.np V.ni) (k : Fin V.ni) (b : Nat) : Option Obj :=
  (ownersOf V db (V.own k)).find? fun o => (db.ix k o).contains b

/-- Under `V.Abs m db`, `ownerOfRow` returns `some o` for the unique owner `o`
containing `b` (uniqueness via `VSch.AbsF.uniq`). -/
theorem ownerOfRow_eq_some {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {k : Fin V.ni} {o : Obj} {b : Nat} (hb : b ∈ db.ix k o) :
    ownerOfRow V db k b = some o := by
  obtain ⟨F, hAF⟩ := hA
  have ho : V.Owner db k o := Classical.byContradiction fun hno => by
    rw [hAF.empty k o hno] at hb
    cases hb
  have hmem : o ∈ ownersOf V db (V.own k) := (mem_ownersOf_ix_iff V db k o).mpr ho
  cases hf : ownerOfRow V db k b with
  | none =>
    simp only [ownerOfRow, List.find?_eq_none, List.contains_eq_mem, decide_eq_true_eq] at hf
    exact absurd hb (hf o hmem)
  | some o' =>
    have hpred := List.find?_some hf
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hpred
    have heq : o' = o := hAF.uniq k o' o b hpred hb
    rw [heq]

theorem inIxB_iff_exists {db : View.State V.np V.ni} {k : Fin V.ni} {b : Nat} :
    inIxB V db k b = true ↔ ∃ o, V.Owner db k o ∧ b ∈ db.ix k o := by
  simp only [inIxB, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    mem_ownersOf_ix_iff]

/-! ## 4. Pure `DbInv` / `GWf` derived facts and preservation lemmas -/

theorem DbInv.owner_of_mem_free {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {o : Obj} {b : Nat} (hf : b ∈ db.free t o) :
    V.OwnerK db (V.poolOwn t) o :=
  Classical.byContradiction fun hno => by
    rw [(h.poolEmpty t o hno).2] at hf; cases hf

theorem DbInv.owner_of_mem_live {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {o : Obj} {b : Nat} (hl : b ∈ db.live t o) :
    V.OwnerK db (V.poolOwn t) o :=
  Classical.byContradiction fun hno => by
    rw [(h.poolEmpty t o hno).1] at hl; cases hl

theorem DbInv.mem_allLive_of_live {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {o : Obj} {b : Nat} (hl : b ∈ db.live t o) :
    b ∈ V.allLive db t :=
  (V.mem_allLive_iff h.poolOrd db t b).mpr ⟨o, h.owner_of_mem_live V hl, hl⟩

theorem DbInv.free_not_live {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {o : Obj} {b : Nat} (hf : b ∈ db.free t o) :
    ∀ t' o', b ∉ db.live t' o' := fun _ _ hl =>
  V.live_not_free h.poolOrd h.nodup
    (fun t'' o'' hno => ⟨(h.poolEmpty t'' o'' hno).2, (h.poolEmpty t'' o'' hno).1⟩)
    (h.mem_allLive_of_live V hl) hf

theorem DbInv.free_not_allLive {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {o : Obj} {b : Nat} (hf : b ∈ db.free t o) :
    ∀ t', b ∉ V.allLive db t' := fun t' hl => by
  obtain ⟨o', -, hlo'⟩ := (V.mem_allLive_iff h.poolOrd db t' b).mp hl
  exact h.free_not_live V hf t' o' hlo'

theorem DbInv.live_apart_at {db : View.State V.np V.ni} (h : DbInv V db)
    {t t' : Fin V.np} {o o' : Obj} {b : Nat}
    (hb : b ∈ db.live t o) (hb' : b ∈ db.live t' o') : t = t' ∧ o = o' :=
  V.live_apart_at h.nodup
    (fun t'' o'' hno => ⟨(h.poolEmpty t'' o'' hno).2, (h.poolEmpty t'' o'' hno).1⟩)
    hb hb'

theorem DbInv.live_apart {db : View.State V.np V.ni} (h : DbInv V db)
    {t t' : Fin V.np} {b : Nat}
    (hb : b ∈ V.allLive db t) (hb' : b ∈ V.allLive db t') : t = t' :=
  V.live_apart h.poolOrd h.nodup
    (fun t'' o'' hno => ⟨(h.poolEmpty t'' o'' hno).2, (h.poolEmpty t'' o'' hno).1⟩)
    hb hb'

theorem DbInv.live_nodup {db : View.State V.np V.ni} (h : DbInv V db) (t : Fin V.np) (o : Obj) :
    (db.live t o).Nodup := by
  by_cases ho : V.OwnerK db (V.poolOwn t) o
  · have ht := nodup_of_flatMap
      (f := fun t => (V.ownersOf db (V.poolOwn t)).flatMap fun o => db.free t o ++ db.live t o)
      (List.mem_finRange t) h.nodup
    have hto := nodup_of_flatMap (f := fun o => db.free t o ++ db.live t o)
      ((V.mem_ownersOf_iff' db (V.poolOwn t) o).mpr ho) ht
    exact (List.nodup_append.mp hto).2.1
  · rw [(h.poolEmpty t o ho).1]; exact List.nodup_nil

theorem DbInv.allLive_nodup {db : View.State V.np V.ni} (h : DbInv V db) (t : Fin V.np) :
    (V.allLive db t).Nodup :=
  V.allLive_nodup h.poolOrd h.nodup t

theorem DbInv.free_nodup {db : View.State V.np V.ni} (h : DbInv V db) (t : Fin V.np) (o : Obj) :
    (db.free t o).Nodup := by
  by_cases ho : V.OwnerK db (V.poolOwn t) o
  · have ht := nodup_of_flatMap
      (f := fun t => (V.ownersOf db (V.poolOwn t)).flatMap fun o => db.free t o ++ db.live t o)
      (List.mem_finRange t) h.nodup
    have hto := nodup_of_flatMap (f := fun o => db.free t o ++ db.live t o)
      ((V.mem_ownersOf_iff' db (V.poolOwn t) o).mpr ho) ht
    exact (List.nodup_append.mp hto).1
  · rw [(h.poolEmpty t o ho).2]; exact List.nodup_nil

theorem GWf.next_not_live {st : GState V} (h : GWf V st) :
    ∀ t' o', st.next ∉ st.db.live t' o' :=
  fun t' o' hl => Nat.lt_irrefl _ (h.ltNext t' o' st.next (Or.inr hl))

theorem GWf.next_not_allLive {st : GState V} (h : GWf V st) :
    ∀ t', st.next ∉ V.allLive st.db t' := fun t' hl => by
  obtain ⟨o', -, hlo'⟩ := (V.mem_allLive_iff h.dbInv.poolOrd st.db t' st.next).mp hl
  exact h.next_not_live V t' o' hlo'

theorem GWf.next_not_free {st : GState V} (h : GWf V st) :
    ∀ t' o', st.next ∉ st.db.free t' o' :=
  fun t' o' hf => Nat.lt_irrefl _ (h.ltNext t' o' st.next (Or.inl hf))

theorem notInIxB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {k : Fin V.ni} {b : Nat} (hb : notInIxB V db k b = true) : ∀ o, b ∉ db.ix k o := by
  intro o
  by_cases ho : V.Owner db k o
  · have hmem : o ∈ ownersOf V db (V.own k) := (mem_ownersOf_ix_iff V db k o).mpr ho
    simp only [notInIxB, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hb
    exact hb o hmem
  · rw [h.ixEmpty k o ho]; simp

theorem notInAnyIxB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {b : Nat} (hb : notInAnyIxB V db b = true) : ∀ k o, b ∉ db.ix k o := by
  simp only [notInAnyIxB, List.all_eq_true, List.mem_finRange, forall_const] at hb
  intro k; exact notInIxB_of_dbInv V h (hb k)

theorem ownedObjsOfRow_iff_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t) (w : Own V.np) (o : Obj) :
    o ∈ ownedObjsOfRow V t b w ↔ V.OwnerK db w o ∧ OfRow b o := by
  cases w with
  | root =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨rfl, hof⟩; exact hof
  | rootInl _ _ =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨⟨_, _, rfl⟩, hof⟩; exact hof
  | rootSub _ _ =>
    simp only [ownedObjsOfRow, VSch.OwnerK, List.not_mem_nil, false_iff]
    rintro ⟨rfl, hof⟩; exact hof
  | rows t' =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro hm
      split at hm
      · rename_i heq; have ht : t' = t := eq_of_beq heq; subst ht
        simp only [List.mem_singleton] at hm; subst hm; exact ⟨⟨b, hb, rfl⟩, rfl⟩
      · simp at hm
    · rintro ⟨⟨b', hb', rfl⟩, hof⟩
      have hbb : b' = b := hof; subst hbb
      have ht : t' = t := DbInv.live_apart V h hb' hb; subst ht
      simp
  | inl t' f n =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro hm
      split at hm
      · rename_i heq; have ht : t' = t := eq_of_beq heq; subst ht
        simp only [List.mem_map, List.mem_range] at hm
        obtain ⟨i, hi, rfl⟩ := hm; exact ⟨⟨b, hb, i, hi, rfl⟩, rfl⟩
      · simp at hm
    · rintro ⟨⟨b', hb', i, hi, rfl⟩, hof⟩
      have hbb : b' = b := hof; subst hbb
      have ht : t' = t := DbInv.live_apart V h hb' hb; subst ht
      simp only [beq_self_eq_true, if_true, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
  | sub t' f fs =>
    simp only [ownedObjsOfRow, VSch.OwnerK]
    constructor
    · intro hm
      split at hm
      · rename_i heq; have ht : t' = t := eq_of_beq heq; subst ht
        simp only [List.mem_singleton] at hm; subst hm; exact ⟨⟨b, hb, rfl⟩, rfl⟩
      · simp at hm
    · rintro ⟨⟨b', hb', rfl⟩, hof⟩
      have hbb : b' = b := hof; subst hbb
      have ht : t' = t := DbInv.live_apart V h hb' hb; subst ht
      simp

theorem ownedIxsEmptyB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t) (he : ownedIxsEmptyB V db t b = true) :
    ∀ k o, OfRow b o → db.ix k o = [] := by
  simp only [ownedIxsEmptyB, List.all_eq_true, List.mem_finRange, forall_const,
    List.isEmpty_iff] at he
  intro k o hof
  by_cases ho : V.Owner db k o
  · exact he k o ((ownedObjsOfRow_iff_of_dbInv V h hb (V.own k) o).mpr
      ⟨(owner_eq_ownerK V db k o).mp ho, hof⟩)
  · exact h.ixEmpty k o ho

theorem ownedIxsUnallocB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t) (he : ownedIxsUnallocB V db t b = true) :
    ∀ k o, V.Owner db k o → OfRow b o → db.iblk k o = none := by
  simp only [ownedIxsUnallocB, List.all_eq_true, List.mem_finRange, forall_const,
    Option.isNone_iff_eq_none] at he
  intro k o ho hof
  exact he k o ((ownedObjsOfRow_iff_of_dbInv V h hb (V.own k) o).mpr
    ⟨(owner_eq_ownerK V db k o).mp ho, hof⟩)

theorem ownedTarysUnallocB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t) (he : ownedTarysUnallocB V db t b = true) :
    ∀ c w o, (c, w) ∈ V.tarys → V.OwnerK db w o → OfRow b o → db.ablk c o = none := by
  simp only [ownedTarysUnallocB, List.all_eq_true, Option.isNone_iff_eq_none] at he
  intro c w o hcw ho hof
  exact he (c, w) hcw o ((ownedObjsOfRow_iff_of_dbInv V h hb w o).mpr ⟨ho, hof⟩)

theorem ownedPoolsEmptyB_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive db t) (he : ownedPoolsEmptyB V db t b = true) :
    ∀ t' o, OfRow b o → db.live t' o = [] ∧ db.free t' o = [] := by
  simp only [ownedPoolsEmptyB, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, List.isEmpty_iff] at he
  intro t' o hof
  by_cases ho : V.OwnerK db (V.poolOwn t') o
  · exact he t' o ((ownedObjsOfRow_iff_of_dbInv V h hb (V.poolOwn t') o).mpr ⟨ho, hof⟩)
  · exact h.poolEmpty t' o ho

theorem ownerOfRow_eq_some_of_dbInv {db : View.State V.np V.ni} (h : DbInv V db)
    {k : Fin V.ni} {o : Obj} {b : Nat} (hb : b ∈ db.ix k o) :
    ownerOfRow V db k b = some o := by
  have ho : V.Owner db k o := Classical.byContradiction fun hno => by
    rw [h.ixEmpty k o hno] at hb; cases hb
  have hmem : o ∈ ownersOf V db (V.own k) := (mem_ownersOf_ix_iff V db k o).mpr ho
  cases hf : ownerOfRow V db k b with
  | none =>
    simp only [ownerOfRow, List.find?_eq_none, List.contains_eq_mem, decide_eq_true_eq] at hf
    exact absurd hb (hf o hmem)
  | some o' =>
    have hpred := List.find?_some hf
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hpred
    rw [h.ixUniq k o' o b hpred hb]

/-! ### `AryEmpty` and `DbInv` preservation across all view state transitions -/

private theorem ownerK_allocAt_of_not_ofRow {db : View.State V.np V.ni}
    (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup)
    (hbl : ∀ t', b ∉ V.allLive db t')
    (hpe : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [])
    {w : Own V.np} {o : Obj} (hno : ¬ OfRow b o) :
    V.OwnerK (V.allocAt db t po b) w o ↔ V.OwnerK db w o := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => rfl
  | rows t' =>
    simp only [VSch.OwnerK]
    constructor
    · rintro ⟨b', hb', rfl⟩
      rcases (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mp hb' with ⟨_, rfl⟩ | hb0
      · exact absurd rfl hno
      · exact ⟨b', hb0, rfl⟩
    · rintro ⟨b', hb', rfl⟩
      exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), rfl⟩
  | inl t' f n =>
    simp only [VSch.OwnerK]
    constructor
    · rintro ⟨b', hb', i, hi, rfl⟩
      rcases (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mp hb' with ⟨_, rfl⟩ | hb0
      · exact absurd rfl hno
      · exact ⟨b', hb0, i, hi, rfl⟩
    · rintro ⟨b', hb', i, hi, rfl⟩
      exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), i, hi, rfl⟩
  | sub t' f fs =>
    simp only [VSch.OwnerK]
    constructor
    · rintro ⟨b', hb', rfl⟩
      rcases (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mp hb' with ⟨_, rfl⟩ | hb0
      · exact absurd rfl hno
      · exact ⟨b', hb0, rfl⟩
    · rintro ⟨b', hb', rfl⟩
      exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), rfl⟩

private theorem ownerK_allocAt_imp {db : View.State V.np V.ni}
    (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup)
    (hbl : ∀ t', b ∉ V.allLive db t')
    (hpe : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [])
    {w : Own V.np} {o : Obj} (ho : V.OwnerK db w o) :
    V.OwnerK (V.allocAt db t po b) w o := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => exact ho
  | rows t' =>
    obtain ⟨b', hb', rfl⟩ := ho
    exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), rfl⟩
  | inl t' f n =>
    obtain ⟨b', hb', i, hi, rfl⟩ := ho
    exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), i, hi, rfl⟩
  | sub t' f fs =>
    obtain ⟨b', hb', rfl⟩ := ho
    exact ⟨b', (mem_allLive_allocAt hord hpo hpo_nd hbl hpe t' b').mpr (Or.inr hb'), rfl⟩

private theorem allocAt_ary_ofRow {db : View.State V.np V.ni} {t : Fin V.np} {po : Obj} {b : Nat}
    {c : FieldCtx} {o : Obj} (hof : OfRow b o) :
    (V.allocAt db t po b).ary c o = [] ∧
    (V.allocAt db t po b).ablk c o = none ∧
    (V.allocAt db t po b).amax c o = 0 := by
  cases o with
  | row b' =>
    have hbb : b' = b := hof; subst hbb; simp [VSch.allocAt]
  | inl r a i =>
    cases r with
    | blk b' => have hbb : b' = b := hof; subst hbb; simp [VSch.allocAt]
    | glob _ | ro _ => cases hof
  | sub r f fs =>
    cases r with
    | blk b' => have hbb : b' = b := hof; subst hbb; simp [VSch.allocAt]
    | glob _ | ro _ => cases hof
  | glob _ | elem _ _ => cases hof

private theorem allocAt_ary_not_ofRow {db : View.State V.np V.ni} {t : Fin V.np} {po : Obj} {b : Nat}
    {c : FieldCtx} {o : Obj} (hno : ¬ OfRow b o) :
    (V.allocAt db t po b).ary c o = db.ary c o ∧
    (V.allocAt db t po b).ablk c o = db.ablk c o ∧
    (V.allocAt db t po b).amax c o = db.amax c o := by
  cases o with
  | row b' =>
    have hne : b' ≠ b := hno; simp [VSch.allocAt, hne]
  | inl r a i =>
    cases r with
    | blk b' => have hne : b' ≠ b := hno; simp [VSch.allocAt, hne]
    | glob _ | ro _ => exact ⟨rfl, rfl, rfl⟩
  | sub r f fs =>
    cases r with
    | blk b' => have hne : b' ≠ b := hno; simp [VSch.allocAt, hne]
    | glob _ | ro _ => exact ⟨rfl, rfl, rfl⟩
  | glob _ | elem _ _ => exact ⟨rfl, rfl, rfl⟩

theorem aryEmpty_allocAt {db : View.State V.np V.ni}
    (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup)
    (hbl : ∀ t', b ∉ V.allLive db t')
    (hpe : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [])
    (h : AryEmpty V db) : AryEmpty V (V.allocAt db t po b) := by
  intro c o hno
  by_cases hof : OfRow b o
  · exact allocAt_ary_ofRow V hof
  · rw [(allocAt_ary_not_ofRow V hof).1, (allocAt_ary_not_ofRow V hof).2.1, (allocAt_ary_not_ofRow V hof).2.2]
    exact h c o fun w hcw ho => hno w hcw (ownerK_allocAt_imp V hord hpo hpo_nd hbl hpe ho)

private theorem ownerK_deallocAt_imp {db : View.State V.np V.ni}
    (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive db t).Nodup) (hnd_po : (db.live t po).Nodup) (hb : b ∈ db.live t po)
    (hpeL : ∀ t' o, OfRow b o → db.live t' o = [])
    {w : Own V.np} {o : Obj} (ho : V.OwnerK (V.deallocAt db t po b) w o) :
    V.OwnerK db w o := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => exact ho
  | rows t' =>
    obtain ⟨b', hb', rfl⟩ := ho
    exact ⟨b', ((mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mp hb').1, rfl⟩
  | inl t' f n =>
    obtain ⟨b', hb', i, hi, rfl⟩ := ho
    exact ⟨b', ((mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mp hb').1, i, hi, rfl⟩
  | sub t' f fs =>
    obtain ⟨b', hb', rfl⟩ := ho
    exact ⟨b', ((mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mp hb').1, rfl⟩

private theorem ownerK_deallocAt_of_not_ofRow {db : View.State V.np V.ni}
    (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive db t).Nodup) (hnd_po : (db.live t po).Nodup) (hb : b ∈ db.live t po)
    (hpeL : ∀ t' o, OfRow b o → db.live t' o = [])
    {w : Own V.np} {o : Obj} (hno : ¬ OfRow b o) :
    V.OwnerK (V.deallocAt db t po b) w o ↔ V.OwnerK db w o := by
  refine ⟨ownerK_deallocAt_imp V hord hpo hpo_nd hnd_t hnd_po hb hpeL, fun ho => ?_⟩
  cases w with
  | root | rootInl _ _ | rootSub _ _ => exact ho
  | rows t' =>
    obtain ⟨b', hb', rfl⟩ := ho
    have hne : b' ≠ b := hno
    exact ⟨b', (mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mpr ⟨hb', fun ⟨_, e⟩ => hne e⟩, rfl⟩
  | inl t' f n =>
    obtain ⟨b', hb', i, hi, rfl⟩ := ho
    have hne : b' ≠ b := hno
    exact ⟨b', (mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mpr ⟨hb', fun ⟨_, e⟩ => hne e⟩, i, hi, rfl⟩
  | sub t' f fs =>
    obtain ⟨b', hb', rfl⟩ := ho
    have hne : b' ≠ b := hno
    exact ⟨b', (mem_allLive_deallocAt hord hpo hpo_nd hnd_t hnd_po hb hpeL t' b').mpr ⟨hb', fun ⟨_, e⟩ => hne e⟩, rfl⟩

theorem aryEmpty_deallocAt {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hb : b ∈ db.live t po)
    (hun : ownedTarysUnallocB V db t b = true)
    (hownP0 : ∀ t' o, OfRow b o → db.live t' o = [] ∧ db.free t' o = []) :
    AryEmpty V (V.deallocAt db t po b) := by
  have hbAll : b ∈ V.allLive db t := h.mem_allLive_of_live V hb
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hnd_t : (V.allLive db t).Nodup := h.allLive_nodup V t
  have hnd_po : (db.live t po).Nodup := h.live_nodup V t po
  have hpeL : ∀ t' o, OfRow b o → db.live t' o = [] := fun t' o hof => (hownP0 t' o hof).1
  intro c o hno
  by_cases hall : ∀ w, (c, w) ∈ V.tarys → ¬ V.OwnerK db w o
  · exact h.aryEmpty c o hall
  · have hex : ∃ w, (c, w) ∈ V.tarys ∧ V.OwnerK db w o :=
      Classical.byContradiction fun hne => hall fun w hcw ho => hne ⟨w, hcw, ho⟩
    obtain ⟨w, hcw, ho⟩ := hex
    have hof : OfRow b o := Classical.byContradiction fun hnot =>
      hno w hcw ((ownerK_deallocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL hnot).mpr ho)
    have hnone : db.ablk c o = none := ownedTarysUnallocB_of_dbInv V h hbAll hun c w o hcw ho hof
    have ⟨hary0, hmax0⟩ := h.aryNoBlk c w hcw o ho hnone
    exact ⟨hary0, hnone, hmax0⟩

theorem aryEmpty_setVal {db : View.State V.np V.ni} (h : AryEmpty V db)
    (o : Obj) (f : Ident) (v : Value) : AryEmpty V (db.setVal o f v) := h

theorem aryEmpty_tupd {db : View.State V.np V.ni} {c : FieldCtx} {w : Own V.np} {o : Obj}
    (hcw : (c, w) ∈ V.tarys) (ho : V.OwnerK db w o) (h : AryEmpty V db)
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    AryEmpty V (V.tupd db c o es B mx) := by
  intro c' o' hno
  have hne : ¬ (c' = c ∧ o' = o) := by
    rintro ⟨rfl, rfl⟩; exact hno w hcw ho
  simp only [VSch.tupd, hne, if_false]
  exact h c' o' hno

theorem aryEmpty_tset {db : View.State V.np V.ni} {c : FieldCtx} {w : Own V.np} {o : Obj}
    (hcw : (c, w) ∈ V.tarys) (ho : V.OwnerK db w o) (h : AryEmpty V db)
    (i : Nat) (f : Ident) (v : Value) :
    AryEmpty V (V.tset db c o i f v) := by
  intro c' o' hno
  have hne : ¬ (c' = c ∧ o' = o) := by
    rintro ⟨rfl, rfl⟩; exact hno w hcw ho
  simp only [VSch.tset, hne, if_false]
  exact h c' o' hno

theorem aryEmpty_setIx {db : View.State V.np V.ni} (h : AryEmpty V db)
    (k : Fin V.ni) (o : Obj) (xs : List Nat) : AryEmpty V (db.setIx k o xs) := h

private theorem flatMap_perm_of_pointwise {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl []
  | a :: rest, h =>
    (h a (by simp)).append (flatMap_perm_of_pointwise rest fun x hx => h x (by simp [hx]))

private theorem dbInv_allocAt_common {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po)
    (hbl : ∀ t', b ∉ V.allLive db t')
    (hnd' : (V.poolRows (V.allocAt db t po b) (V.allocAt db t po b).free).Nodup) :
    DbInv V (V.allocAt db t po b) := by
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hpeL : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [] :=
    fun t'' o hno => (h.poolEmpty t'' o hno).1
  refine ⟨h.poolOrd, hnd', ?_, ?_, h.ixUniq, ?_,
    aryEmpty_allocAt V h.poolOrd hpo hpo_nd hbl hpeL h.aryEmpty, ?_, ?_, ?_⟩
  · intro t' o hno
    have hno0 : ¬ V.OwnerK db (V.poolOwn t') o :=
      fun ho0 => hno (ownerK_allocAt_imp V h.poolOrd hpo hpo_nd hbl hpeL ho0)
    have hne : ¬ (t' = t ∧ o = po) := by
      rintro ⟨rfl, rfl⟩; exact hno0 hpo
    simp only [VSch.allocAt, hne, if_false]
    exact h.poolEmpty t' o hno0
  · intro k o r hr
    exact (mem_allLive_allocAt h.poolOrd hpo hpo_nd hbl hpeL (V.elem k) r).mpr (Or.inr (h.ixLive k o r hr))
  · intro k o hno
    exact h.ixEmpty k o fun ho => hno ((owner_eq_ownerK V _ k o).mpr
      (ownerK_allocAt_imp V h.poolOrd hpo hpo_nd hbl hpeL ((owner_eq_ownerK V db k o).mp ho)))
  · intro c w hcw o ho hnone
    by_cases hof : OfRow b o
    · exact ⟨(allocAt_ary_ofRow V hof).1, (allocAt_ary_ofRow V hof).2.2⟩
    · have ho0 := (ownerK_allocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hbl hpeL hof).mp ho
      rw [(allocAt_ary_not_ofRow V hof).1, (allocAt_ary_not_ofRow V hof).2.2]
      rw [(allocAt_ary_not_ofRow V hof).2.1] at hnone
      exact h.aryNoBlk c w hcw o ho0 hnone
  · intro c w hcw o ob ho hsome
    by_cases hof : OfRow b o
    · rw [(allocAt_ary_ofRow V hof).2.1] at hsome; cases hsome
    · have ho0 := (ownerK_allocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hbl hpeL hof).mp ho
      rw [(allocAt_ary_not_ofRow V hof).2.2]
      rw [(allocAt_ary_not_ofRow V hof).2.1] at hsome
      exact h.aryPos c w hcw o ob ho0 hsome
  · intro c w hcw o ho
    by_cases hof : OfRow b o
    · rw [(allocAt_ary_ofRow V hof).1, (allocAt_ary_ofRow V hof).2.2]; exact Nat.le_refl 0
    · have ho0 := (ownerK_allocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hbl hpeL hof).mp ho
      rw [(allocAt_ary_not_ofRow V hof).1, (allocAt_ary_not_ofRow V hof).2.2]
      exact h.aryLe c w hcw o ho0

/-- `DbInv` preservation when popping the head `b` of `db.free t po`. -/
theorem dbInv_allocAt_head {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {b : Nat} {rest : List Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hf : db.free t po = b :: rest) :
    DbInv V (V.allocAt db t po b) := by
  have hbl : ∀ t', b ∉ V.allLive db t' := h.free_not_allLive V (hf ▸ List.mem_cons_self ..)
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hpeFL : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.free t'' o = [] ∧ db.live t'' o = [] :=
    fun t'' o hno => ⟨(h.poolEmpty t'' o hno).2, (h.poolEmpty t'' o hno).1⟩
  have hpeL : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [] :=
    fun t'' o hno => (h.poolEmpty t'' o hno).1
  refine dbInv_allocAt_common V h hpo hbl ?_
  have hperm : (V.poolRows (V.allocAt db t po b) (V.allocAt db t po b).free).Perm (V.poolRows db db.free) := by
    unfold VSch.poolRows
    refine flatMap_perm_of_pointwise (List.finRange V.np) fun t' _ => ?_
    by_cases ht : t' = t
    · subst ht
      have hown_eq : V.ownersOf (V.allocAt db t' po b) (V.poolOwn t') = V.ownersOf db (V.poolOwn t') :=
        ownersOf_allocAt_eq h.poolOrd hpo hpo_nd hbl hpeL (fun e => Nat.lt_irrefl t'.val (h.poolOrd t' t' e))
      rw [hown_eq]
      refine flatMap_perm_of_pointwise _ fun o _ => ?_
      by_cases ho : o = po
      · subst ho
        simp only [VSch.allocAt, and_self, if_true, hf, List.tail_cons]
        exact List.perm_middle
      · simp [VSch.allocAt, ho]
    · rw [poolRows_allocAt_inner_ne h.poolOrd hpo hpo_nd hbl hpeFL
        (fun t'' o hne => by
          have hne' : ¬ (t'' = t ∧ o = po) := fun ⟨e1, e2⟩ => hne (by rw [e1, e2])
          simp [VSch.allocAt, hne']) ht]
  exact hperm.nodup_iff.mpr h.nodup

/-- `DbInv` preservation when allocating a fresh row `b` (not in any `free t' o' ++ live t' o'`). -/
theorem dbInv_allocAt_fresh {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hf : db.free t po = [])
    (hfresh : ∀ t' o', b ∉ db.free t' o' ∧ b ∉ db.live t' o') :
    DbInv V (V.allocAt db t po b) := by
  have hbl : ∀ t', b ∉ V.allLive db t' := fun t' hl => by
    obtain ⟨o', -, hlo'⟩ := (V.mem_allLive_iff h.poolOrd db t' b).mp hl
    exact (hfresh t' o').2 hlo'
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hpeFL : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.free t'' o = [] ∧ db.live t'' o = [] :=
    fun t'' o hno => ⟨(h.poolEmpty t'' o hno).2, (h.poolEmpty t'' o hno).1⟩
  have hpeL : ∀ t'' o, ¬ V.OwnerK db (V.poolOwn t'') o → db.live t'' o = [] :=
    fun t'' o hno => (h.poolEmpty t'' o hno).1
  refine dbInv_allocAt_common V h hpo hbl ?_
  have hperm : (V.poolRows (V.allocAt db t po b) (V.allocAt db t po b).free).Perm
      (b :: V.poolRows db db.free) := by
    have hstep : (V.poolRows (V.allocAt db t po b) (V.allocAt db t po b).free).Perm
        ((List.finRange V.np).flatMap fun t' =>
          if t' = t then b :: (V.ownersOf db (V.poolOwn t')).flatMap (fun o => db.free t' o ++ db.live t' o)
          else (V.ownersOf db (V.poolOwn t')).flatMap (fun o => db.free t' o ++ db.live t' o)) := by
      unfold VSch.poolRows
      refine flatMap_perm_of_pointwise (List.finRange V.np) fun t' _ => ?_
      by_cases ht : t' = t
      · subst ht
        simp only [if_true]
        have hown_eq : V.ownersOf (V.allocAt db t' po b) (V.poolOwn t') = V.ownersOf db (V.poolOwn t') :=
          ownersOf_allocAt_eq h.poolOrd hpo hpo_nd hbl hpeL (fun e => Nat.lt_irrefl t'.val (h.poolOrd t' t' e))
        rw [hown_eq]
        have hinner : (fun o => (V.allocAt db t' po b).free t' o ++ (V.allocAt db t' po b).live t' o) =
            (fun o => if o = po then b :: (db.free t' o ++ db.live t' o) else db.free t' o ++ db.live t' o) := by
          funext o
          by_cases ho : o = po
          · subst ho; simp [VSch.allocAt, hf]
          · simp [VSch.allocAt, ho]
        rw [hinner]
        exact flatMap_insert_perm hpo_nd ((V.mem_ownersOf_iff' db (V.poolOwn t') po).mpr hpo)
      · simp only [ht, if_false]
        rw [poolRows_allocAt_inner_ne h.poolOrd hpo hpo_nd hbl hpeFL
          (fun t'' o hne => by
            have hne' : ¬ (t'' = t ∧ o = po) := fun ⟨e1, e2⟩ => hne (by rw [e1, e2])
            simp [VSch.allocAt, hne']) ht]
    exact hstep.trans (flatMap_insert_perm (finRange_nodup V.np) (List.mem_finRange t))
  rw [hperm.nodup_iff, List.nodup_cons]
  refine ⟨?_, h.nodup⟩
  unfold VSch.poolRows
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, not_exists]
  intro t' o' hmem
  exact hmem.2.elim (hfresh t' o').1 (hfresh t' o').2

/-- `DbInv` preservation for `V.deallocAt` under `poolDelete` preconditions. -/
theorem dbInv_deallocAt {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po) (hb : b ∈ db.live t po)
    (hout : ∀ k o, b ∉ db.ix k o)
    (hown0 : ∀ k o, OfRow b o → db.ix k o = [])
    (hun : ownedTarysUnallocB V db t b = true)
    (hownP0 : ∀ t' o, OfRow b o → db.live t' o = [] ∧ db.free t' o = []) :
    DbInv V (V.deallocAt db t po b) := by
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hnd_t : (V.allLive db t).Nodup := h.allLive_nodup V t
  have hnd_po : (db.live t po).Nodup := h.live_nodup V t po
  have hpeL : ∀ t' o, OfRow b o → db.live t' o = [] := fun t' o hof => (hownP0 t' o hof).1
  have hnd' : (V.poolRows (V.deallocAt db t po b) (V.deallocAt db t po b).free).Nodup := by
    have hperm : (V.poolRows (V.deallocAt db t po b) (V.deallocAt db t po b).free).Perm
        (V.poolRows db db.free) := by
      unfold VSch.poolRows
      refine flatMap_perm_of_pointwise (List.finRange V.np) fun t' _ => ?_
      by_cases ht : t' = t
      · subst ht
        have hown_eq : V.ownersOf (V.deallocAt db t' po b) (V.poolOwn t') = V.ownersOf db (V.poolOwn t') :=
          ownersOf_deallocAt_eq h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
            (fun e => Nat.lt_irrefl t'.val (h.poolOrd t' t' e))
        rw [hown_eq]
        refine flatMap_perm_of_pointwise _ fun o _ => ?_
        by_cases ho : o = po
        · subst ho
          simp only [VSch.deallocAt, and_self, if_true]
          have h1 : (b :: db.free t' o ++ (db.live t' o).erase b).Perm
              (db.free t' o ++ b :: (db.live t' o).erase b) := List.perm_middle.symm
          exact h1.trans ((List.Perm.refl _).append (List.perm_cons_erase hb).symm)
        · simp [VSch.deallocAt, ho]
      · have hfg : ∀ o, (V.deallocAt db t po b).free t' o ++ (V.deallocAt db t po b).live t' o =
            db.free t' o ++ db.live t' o := fun o => by simp [VSch.deallocAt, ht]
        have hsp := allLive_deallocAt_split h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
        cases hw : V.poolOwn t' with
        | root | rootInl _ _ | rootSub _ _ => simp [VSch.ownersOf, hfg]
        | rows pt =>
          by_cases ept : pt = t
          · subst ept
            obtain ⟨l1, l2, hl1, hl2⟩ := hsp
            simp only [VSch.ownersOf, List.flatMap_map, hl1, hl2, List.flatMap_append, List.flatMap_cons]
            rw [(hownP0 t' (.row b) rfl).1, (hownP0 t' (.row b) rfl).2]
            simp [hfg]
          · have hown_eq := ownersOf_deallocAt_eq h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
              (w := .rows pt) (by simp [Own.parentPool, ept])
            rw [hown_eq]; simp [hfg]
        | inl pt f n =>
          by_cases ept : pt = t
          · subst ept
            obtain ⟨l1, l2, hl1, hl2⟩ := hsp
            simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map, hl1, hl2,
              List.flatMap_append, List.flatMap_cons]
            have hzero : ((List.range n).flatMap fun i =>
                (db.free t' (.inl (.blk b) f i) ++ db.live t' (.inl (.blk b) f i))) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro i _
              rw [(hownP0 t' (.inl (.blk b) f i) rfl).1, (hownP0 t' (.inl (.blk b) f i) rfl).2]; rfl
            simp [hfg, hzero]
          · have hown_eq := ownersOf_deallocAt_eq h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
              (w := .inl pt f n) (by simp [Own.parentPool, ept])
            rw [hown_eq]; simp [hfg]
        | sub pt f fs =>
          by_cases ept : pt = t
          · subst ept
            obtain ⟨l1, l2, hl1, hl2⟩ := hsp
            simp only [VSch.ownersOf, List.flatMap_map, hl1, hl2, List.flatMap_append, List.flatMap_cons]
            rw [(hownP0 t' (.sub (.blk b) f fs) rfl).1, (hownP0 t' (.sub (.blk b) f fs) rfl).2]
            simp [hfg]
          · have hown_eq := ownersOf_deallocAt_eq h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
              (w := .sub pt f fs) (by simp [Own.parentPool, ept])
            rw [hown_eq]; simp [hfg]
    exact hperm.nodup_iff.mpr h.nodup
  refine ⟨h.poolOrd, hnd', ?_, ?_, h.ixUniq, ?_,
    aryEmpty_deallocAt V h hpo hb hun hownP0, ?_, ?_, ?_⟩
  · intro t' o hno
    have hnotPo : ¬ (t' = t ∧ o = po) := by
      rintro ⟨rfl, rfl⟩
      have hown_eq := ownersOf_deallocAt_eq h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL
        (fun e => Nat.lt_irrefl t'.val (h.poolOrd t' t' e))
      have hpo' : V.OwnerK (V.deallocAt db t' o b) (V.poolOwn t') o :=
        (V.mem_ownersOf_iff' _ _ _).mp (hown_eq ▸ (V.mem_ownersOf_iff' db _ _).mpr hpo)
      exact hno hpo'
    simp only [VSch.deallocAt, hnotPo, if_false]
    by_cases hof : OfRow b o
    · exact hownP0 t' o hof
    · exact h.poolEmpty t' o fun ho => hno
        ((ownerK_deallocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL hof).mpr ho)
  · intro k o r hr
    have hrl := h.ixLive k o r hr
    have hne : r ≠ b := fun e => hout k o (e ▸ hr)
    exact (mem_allLive_deallocAt h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL (V.elem k) r).mpr ⟨hrl, fun ⟨_, e⟩ => hne e⟩
  · intro k o hno
    by_cases hof : OfRow b o
    · exact hown0 k o hof
    · exact h.ixEmpty k o fun ho => hno ((owner_eq_ownerK V _ k o).mpr
        ((ownerK_deallocAt_of_not_ofRow V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL hof).mpr
          ((owner_eq_ownerK V db k o).mp ho)))
  · intro c w hcw o ho hnone
    exact h.aryNoBlk c w hcw o (ownerK_deallocAt_imp V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL ho) hnone
  · intro c w hcw o ob ho hsome
    exact h.aryPos c w hcw o ob (ownerK_deallocAt_imp V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL ho) hsome
  · intro c w hcw o ho
    exact h.aryLe c w hcw o (ownerK_deallocAt_imp V h.poolOrd hpo hpo_nd hnd_t hnd_po hb hpeL ho)

/-- `DbInv` preservation for `State.setVal` (only `val` changes). -/
theorem dbInv_setVal {db : View.State V.np V.ni} (h : DbInv V db)
    (o : Obj) (f : Ident) (v : Value) : DbInv V (db.setVal o f v) :=
  ⟨h.poolOrd, h.nodup, h.poolEmpty, h.ixLive, h.ixUniq, h.ixEmpty, h.aryEmpty, h.aryNoBlk, h.aryPos, h.aryLe⟩

/-- `DbInv` preservation for `V.tupd` at a live owner `(c, w) ∈ V.tarys`. -/
theorem dbInv_tupd {db : View.State V.np V.ni} (h : DbInv V db)
    {c : FieldCtx} {w : Own V.np} {o : Obj} (hcw : (c, w) ∈ V.tarys) (ho : V.OwnerK db w o)
    {es : List Tary.Row} {B : Option Nat} {mx : Nat}
    (hnone : B = none → es = [] ∧ mx = 0)
    (hpos : ∀ b, B = some b → 0 < mx)
    (hle : es.length ≤ mx) :
    DbInv V (V.tupd db c o es B mx) := by
  refine ⟨h.poolOrd, h.nodup, h.poolEmpty, h.ixLive, h.ixUniq, h.ixEmpty,
    aryEmpty_tupd V hcw ho h.aryEmpty es B mx, ?_, ?_, ?_⟩
  · intro c' w' hcw' o' ho' hn'
    by_cases heq : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [VSch.tupd, and_self, if_true] at hn' ⊢
      exact hnone hn'
    · simp only [VSch.tupd, heq, if_false] at hn' ⊢
      exact h.aryNoBlk c' w' hcw' o' ho' hn'
  · intro c' w' hcw' o' ob ho' hs'
    by_cases heq : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [VSch.tupd, and_self, if_true] at hs' ⊢
      exact hpos ob hs'
    · simp only [VSch.tupd, heq, if_false] at hs' ⊢
      exact h.aryPos c' w' hcw' o' ob ho' hs'
  · intro c' w' hcw' o' ho'
    by_cases heq : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [VSch.tupd, and_self, if_true]
      exact hle
    · simp only [VSch.tupd, heq, if_false]
      exact h.aryLe c' w' hcw' o' ho'

/-- `DbInv` preservation for `V.tset` at a live owner `(c, w) ∈ V.tarys` and valid index `i < (db.ary c o).length`. -/
theorem dbInv_tset {db : View.State V.np V.ni} (h : DbInv V db)
    {c : FieldCtx} {w : Own V.np} {o : Obj} (hcw : (c, w) ∈ V.tarys) (ho : V.OwnerK db w o)
    {i : Nat} (hi : i < (db.ary c o).length) (f : Ident) (v : Value) :
    DbInv V (V.tset db c o i f v) := by
  refine ⟨h.poolOrd, h.nodup, h.poolEmpty, h.ixLive, h.ixUniq, h.ixEmpty,
    aryEmpty_tset V hcw ho h.aryEmpty i f v, ?_, ?_, ?_⟩
  · intro c' w' hcw' o' ho' hn'
    by_cases heq : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      have ⟨hary0, _⟩ := h.aryNoBlk c' w' hcw' o' ho' hn'
      rw [hary0] at hi; simp at hi
    · simp only [VSch.tset, heq, if_false]
      exact h.aryNoBlk c' w' hcw' o' ho' hn'
  · exact h.aryPos
  · intro c' w' hcw' o' ho'
    by_cases heq : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [VSch.tset, and_self, if_true, List.length_set]
      exact h.aryLe c' w' hcw' o' ho'
    · simp only [VSch.tset, heq, if_false]
      exact h.aryLe c' w' hcw' o' ho'

/-- `DbInv` preservation for `State.setIx` on insert at live owner `o` of live row `b` outside index `k`. -/
theorem dbInv_setIx_insert {db : View.State V.np V.ni} (h : DbInv V db)
    {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner db k o) (hb : b ∈ V.allLive db (V.elem k)) (hout : ∀ o', b ∉ db.ix k o') :
    DbInv V (db.setIx k o ((V.ix k).insN (V.key db k) (db.ix k o) b)) := by
  refine ⟨h.poolOrd, h.nodup, h.poolEmpty, ?_, ?_, ?_, h.aryEmpty, h.aryNoBlk, h.aryPos, h.aryLe⟩
  · intro k' o' r hr
    by_cases heq : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [State.setIx, State.setIxC, and_self, if_true] at hr
      rcases (V.mem_insN k' (V.key db k') (db.ix k' o') b r).mp hr with rfl | hr0
      · exact hb
      · exact h.ixLive k' o' r hr0
    · simp only [State.setIx, State.setIxC, heq, if_false] at hr
      exact h.ixLive k' o' r hr
  · intro k' o1 o2 r h1 h2
    by_cases hk : k' = k
    · subst hk
      by_cases h1o : o1 = o <;> by_cases h2o : o2 = o
      · rw [h1o, h2o]
      · subst h1o
        simp only [State.setIx, State.setIxC, and_self, if_true] at h1
        simp only [State.setIx, State.setIxC, h2o, and_false, if_false] at h2
        rcases (V.mem_insN k' (V.key db k') (db.ix k' o1) b r).mp h1 with rfl | hr0
        · exact absurd h2 (hout o2)
        · exact h.ixUniq k' o1 o2 r hr0 h2
      · subst h2o
        simp only [State.setIx, State.setIxC, h1o, and_false, if_false] at h1
        simp only [State.setIx, State.setIxC, and_self, if_true] at h2
        rcases (V.mem_insN k' (V.key db k') (db.ix k' o2) b r).mp h2 with rfl | hr0
        · exact absurd h1 (hout o1)
        · exact h.ixUniq k' o1 o2 r h1 hr0
      · simp only [State.setIx, State.setIxC, h1o, h2o, and_false, if_false] at h1 h2
        exact h.ixUniq k' o1 o2 r h1 h2
    · simp only [State.setIx, State.setIxC, hk, false_and, if_false] at h1 h2
      exact h.ixUniq k' o1 o2 r h1 h2
  · intro k' o' hno
    by_cases heq : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq; exact absurd ho hno
    · simp only [State.setIx, State.setIxC, heq, if_false]; exact h.ixEmpty k' o' hno

/-- `DbInv` preservation for `State.setIx` on remove (`(db.ix k o).erase b`). -/
theorem dbInv_setIx_remove {db : View.State V.np V.ni} (h : DbInv V db)
    (k : Fin V.ni) (o : Obj) (b : Nat) :
    DbInv V (db.setIx k o ((db.ix k o).erase b)) := by
  have hsub : ∀ k' o' r, r ∈ (db.setIx k o ((db.ix k o).erase b)).ix k' o' → r ∈ db.ix k' o' := by
    intro k' o' r hr
    by_cases heq : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [State.setIx, State.setIxC, and_self, if_true] at hr
      exact List.mem_of_mem_erase hr
    · simp only [State.setIx, State.setIxC, heq, if_false] at hr; exact hr
  refine ⟨h.poolOrd, h.nodup, h.poolEmpty, fun k' o' r hr => h.ixLive k' o' r (hsub k' o' r hr),
    fun k' o1 o2 r h1 h2 => h.ixUniq k' o1 o2 r (hsub k' o1 r h1) (hsub k' o2 r h2),
    ?_, h.aryEmpty, h.aryNoBlk, h.aryPos, h.aryLe⟩
  intro k' o' hno
  by_cases heq : k' = k ∧ o' = o
  · obtain ⟨rfl, rfl⟩ := heq
    simp only [State.setIx, State.setIxC, and_self, if_true, h.ixEmpty k' o' hno, List.erase_nil]
  · simp only [State.setIx, State.setIxC, heq, if_false]; exact h.ixEmpty k' o' hno

/-- `DbInv` preservation for `State.setIxCB` when keeping the index's row list unchanged (updating only `cap` and `iblk`). -/
theorem dbInv_setIxCB_cap {db : View.State V.np V.ni} (h : DbInv V db)
    (k : Fin V.ni) (o : Obj) (c : Nat) (b : Option Nat) :
    DbInv V (db.setIxCB k o (db.ix k o) c b) := by
  have hix : (db.setIxCB k o (db.ix k o) c b).ix = db.ix := by
    funext k' o'
    simp only [State.setIxCB]
    split
    · next heq => obtain ⟨rfl, rfl⟩ := heq; rfl
    · rfl
  refine ⟨h.poolOrd, h.nodup, h.poolEmpty,
    fun k' o' r hr => by rw [hix] at hr; exact h.ixLive k' o' r hr,
    fun k' o1 o2 r h1 h2 => by rw [hix] at h1 h2; exact h.ixUniq k' o1 o2 r h1 h2,
    fun k' o' hno => by rw [hix]; exact h.ixEmpty k' o' hno,
    h.aryEmpty, h.aryNoBlk, h.aryPos, h.aryLe⟩

/-- `DbInv` preservation for `poolReserveDb`: prepending fresh, nodup row ids disjoint from
all existing free/live rows preserves `DbInv`. -/
theorem dbInv_poolReserve {db : View.State V.np V.ni} (h : DbInv V db)
    {t : Fin V.np} {po : Obj} {fresh : List Nat}
    (hpo : V.OwnerK db (V.poolOwn t) po)
    (hndF : fresh.Nodup)
    (hfresh : ∀ b ∈ fresh, ∀ t' o', b ∉ db.free t' o' ∧ b ∉ db.live t' o') :
    DbInv V (ExactAlloc.poolReserveDb V db t po fresh) := by
  have hpo_nd : (V.ownersOf db (V.poolOwn t)).Nodup := V.ownersOf_nodup h.poolOrd h.nodup (V.poolOwn t)
  have hnd' : (V.poolRows (ExactAlloc.poolReserveDb V db t po fresh)
      (ExactAlloc.poolReserveDb V db t po fresh).free).Nodup := by
    have hstep : (V.poolRows (ExactAlloc.poolReserveDb V db t po fresh)
          (ExactAlloc.poolReserveDb V db t po fresh).free).Perm
        ((List.finRange V.np).flatMap fun t' =>
          if t' == t then fresh ++ (V.ownersOf db (V.poolOwn t')).flatMap (fun o => db.free t' o ++ db.live t' o)
          else (V.ownersOf db (V.poolOwn t')).flatMap (fun o => db.free t' o ++ db.live t' o)) := by
      unfold VSch.poolRows
      refine flatMap_perm_of_pointwise (List.finRange V.np) fun t' _ => ?_
      by_cases he : t' = t
      · subst he
        simp only [beq_self_eq_true, if_true]
        have hinner : ((V.ownersOf db (V.poolOwn t')).flatMap fun o =>
              (ExactAlloc.poolReserveDb V db t' po fresh).free t' o ++ db.live t' o) =
            ((V.ownersOf db (V.poolOwn t')).flatMap fun o =>
              if o == po then fresh ++ (db.free t' o ++ db.live t' o) else db.free t' o ++ db.live t' o) := by
          congr 1; funext o
          by_cases ho : o = po
          · subst ho; simp [ExactAlloc.poolReserveDb, List.append_assoc]
          · simp [ExactAlloc.poolReserveDb, ho]
        change ((V.ownersOf db (V.poolOwn t')).flatMap fun o =>
          (ExactAlloc.poolReserveDb V db t' po fresh).free t' o ++ db.live t' o).Perm _
        rw [hinner]
        exact ExactAlloc.flatMap_prepend_perm hpo_nd ((V.mem_ownersOf_iff' db (V.poolOwn t') po).mpr hpo) fresh
      · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, if_false]
        have hinner : ∀ o, (ExactAlloc.poolReserveDb V db t po fresh).free t' o = db.free t' o := fun o => by
          simp [ExactAlloc.poolReserveDb, he]
        change ((V.ownersOf db (V.poolOwn t')).flatMap fun o =>
          (ExactAlloc.poolReserveDb V db t po fresh).free t' o ++ db.live t' o).Perm _
        simp only [hinner]; exact List.Perm.refl _
    have hperm := hstep.trans
      (ExactAlloc.flatMap_prepend_perm (finRange_nodup V.np) (List.mem_finRange t) fresh)
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hndF, h.nodup, fun a ha b hb heq => ?_⟩
    subst heq
    obtain ⟨t', -, hmem1⟩ := List.mem_flatMap.mp hb
    obtain ⟨o', -, hmem2⟩ := List.mem_flatMap.mp hmem1
    rcases List.mem_append.mp hmem2 with hf | hl
    · exact (hfresh a ha t' o').1 hf
    · exact (hfresh a ha t' o').2 hl
  refine ⟨h.poolOrd, hnd', ?_, h.ixLive, h.ixUniq, h.ixEmpty, h.aryEmpty, h.aryNoBlk, h.aryPos, h.aryLe⟩
  intro t' o hno
  have hne : ¬ (t' = t ∧ o = po) := by
    rintro ⟨rfl, rfl⟩; exact hno hpo
  simp only [ExactAlloc.poolReserveDb]
  have hbeq : (t' == t && o == po) = false := by
    by_cases ht : t' = t
    · subst ht; have ho : o ≠ po := fun e => hne ⟨rfl, e⟩
      simp [beq_eq_false_iff_ne.mpr ho]
    · simp [beq_eq_false_iff_ne.mpr ht]
  simp only [hbeq, Bool.false_eq_true, if_false]
  exact h.poolEmpty t' o hno

end PreHelpers

end Amcc.View.GStore
