import Amcc.View.ExactAlloc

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

/-! ## 1. State and coupling -/

/-- Generic store state for any AMCC schema view `V`: the pure abstract
database plus the allocator oracle, history, and fresh-block counter. -/
structure GState {p : Program} (V : VSch p) where
  db   : View.State V.np V.ni
  al   : CSubset.Alloc
  ah   : List CSubset.AllocEv
  next : Nat

/-- Coupling invariant: memory `m` represents `st.db` and has the exact
allocator state recorded in `st`. -/
def GAbs {p : Program} (V : VSch p) (m : Mem) (st : GState V) : Prop :=
  V.Abs m st.db ∧ m.al = st.al ∧ m.ah = st.ah ∧ m.next = st.next

/-! ## 2. Footprint abstraction (`Slot`, `SlotVal`, `read`, `SameOutside`) -/

/-- Addressable slots of `GState V`. Extending the store with a new container
kind adds a constructor here, to `SlotVal`, and to `read` without changing
`SameOutside` or any existing frame theorem. -/
inductive Slot {p : Program} (V : VSch p) where
  | pool   (t : Fin V.np)
  | val    (o : Obj) (f : Ident)
  | ix     (k : Fin V.ni) (o : Obj)
  | ary    (c : FieldCtx) (o : Obj)
  | alloc
  | oracle

/-- Value observed at a `Slot`. -/
inductive SlotVal where
  | pool   (live free : List Nat)
  | val    (v : Value)
  | ix     (rows : List Nat) (cap : Nat)
  | ary    (rows : List Tary.Row) (blk : Option Nat) (max : Nat)
  | alloc  (ah : List CSubset.AllocEv) (next : Nat)
  | oracle (al : CSubset.Alloc)

/-- Read the current value of a slot from `GState V`. -/
def read {p : Program} (V : VSch p) : Slot V → GState V → SlotVal
  | .pool t,   st => .pool (st.db.live t) (st.db.free t)
  | .val o f,  st => .val (st.db.val o f)
  | .ix k o,   st => .ix (st.db.ix k o) (st.db.cap k o)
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
      | mk live free val ix cap ary ablk amax =>
        cases db' with
        | mk live' free' val' ix' cap' ary' ablk' amax' =>
          have hpool : ∀ t, live' t = live t ∧ free' t = free t := fun t => by
            have := h (.pool t) id
            simp only [read, SlotVal.pool.injEq] at this
            exact this
          have hval : ∀ o f, val' o f = val o f := fun o f => by
            have := h (.val o f) id
            simp only [read, SlotVal.val.injEq] at this
            exact this
          have hix : ∀ k o, ix' k o = ix k o ∧ cap' k o = cap k o := fun k o => by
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
          have hlive : live' = live := funext fun t => (hpool t).1
          have hfree : free' = free := funext fun t => (hpool t).2
          have hvalF : val' = val := funext fun o => funext fun f => hval o f
          have hixF  : ix' = ix := funext fun k => funext fun o => (hix k o).1
          have hcapF : cap' = cap := funext fun k => funext fun o => (hix k o).2
          have haryF : ary' = ary := funext fun c => funext fun o => (hary c o).1
          have hablF : ablk' = ablk := funext fun c => funext fun o => (hary c o).2.1
          have hamaF : amax' = amax := funext fun c => funext fun o => (hary c o).2.2
          subst hlive hfree hvalF hixF hcapF haryF hablF hamaF horacle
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
    (h : SameOutside V fp st st') {t : Fin V.np} (hn : ¬ fp (.pool t)) :
    st'.db.live t = st.db.live t := by
  have := h (.pool t) hn; simp only [read, SlotVal.pool.injEq] at this; exact this.1

theorem SameOutside.free {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {t : Fin V.np} (hn : ¬ fp (.pool t)) :
    st'.db.free t = st.db.free t := by
  have := h (.pool t) hn; simp only [read, SlotVal.pool.injEq] at this; exact this.2

theorem SameOutside.val {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {o : Obj} {f : Ident} (hn : ¬ fp (.val o f)) :
    st'.db.val o f = st.db.val o f := by
  have := h (.val o f) hn; simp only [read, SlotVal.val.injEq] at this; exact this

theorem SameOutside.ix {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {k : Fin V.ni} {o : Obj} (hn : ¬ fp (.ix k o)) :
    st'.db.ix k o = st.db.ix k o := by
  have := h (.ix k o) hn; simp only [read, SlotVal.ix.injEq] at this; exact this.1

theorem SameOutside.cap {fp : Slot V → Prop} {st st' : GState V}
    (h : SameOutside V fp st st') {k : Fin V.ni} {o : Obj} (hn : ¬ fp (.ix k o)) :
    st'.db.cap k o = st.db.cap k o := by
  have := h (.ix k o) hn; simp only [read, SlotVal.ix.injEq] at this; exact this.2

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
def ownersOf (db : View.State V.np V.ni) : Own V.np → List Obj
  | .root      => [.glob V.g]
  | .rows t    => (db.live t).map .row
  | .inl t f n => (db.live t).flatMap fun b => (List.range n).map fun i => .inl (.blk b) f i

theorem mem_ownersOf_iff (db : View.State V.np V.ni) (w : Own V.np) (o : Obj) :
    o ∈ ownersOf V db w ↔ V.OwnerK db w o := by
  cases w with
  | root => simp [ownersOf, VSch.OwnerK]
  | rows t =>
    simp only [ownersOf, VSch.OwnerK, List.mem_map]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩⟩
  | inl t f n =>
    simp only [ownersOf, VSch.OwnerK, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨b, hb, i, hi, h⟩; exact ⟨b, hb, i, hi, h.symm⟩
    · rintro ⟨b, hb, i, hi, h⟩; exact ⟨b, hb, i, hi, h.symm⟩

theorem owner_eq_ownerK (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) :
    V.Owner db k o ↔ V.OwnerK db (V.own k) o := by
  unfold VSch.Owner VSch.OwnerK; rfl

theorem mem_ownersOf_ix_iff (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) :
    o ∈ ownersOf V db (V.own k) ↔ V.Owner db k o :=
  (mem_ownersOf_iff V db (V.own k) o).trans (owner_eq_ownerK V db k o).symm

/-- Computable decision of `V.OwnerK db w o`. -/
def isOwnerB (db : View.State V.np V.ni) : Own V.np → Obj → Bool
  | .root,      o               => decide (o = .glob V.g)
  | .rows t,    .row b          => (db.live t).contains b
  | .inl t f n, .inl (.blk b) f' i => (db.live t).contains b && decide (f' = f) && decide (i < n)
  | _,          _               => false

theorem isOwnerB_iff (db : View.State V.np V.ni) (w : Own V.np) (o : Obj) :
    isOwnerB V db w o = true ↔ V.OwnerK db w o := by
  cases w with
  | root => simp [isOwnerB, VSch.OwnerK]
  | rows t =>
    cases o with
    | row b => simp [isOwnerB, VSch.OwnerK, List.contains_eq_mem]
    | glob _ | inl _ _ _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]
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
    | row _ | glob _ | elem _ _ => simp [isOwnerB, VSch.OwnerK]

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
  | .root       => []
  | .rows t'    => if t' == t then [.row b] else []
  | .inl t' f n => if t' == t then (List.range n).map fun i => .inl (.blk b) f i else []

theorem ownedObjsOfRow_iff {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ db.live t)
    (w : Own V.np) (o : Obj) :
    o ∈ ownedObjsOfRow V t b w ↔ V.OwnerK db w o ∧ OfRow b o := by
  obtain ⟨F, hAF⟩ := hA
  cases w with
  | root =>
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
      have ht : t' = t := V.live_apart hAF.nodup hb' hb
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
      have ht : t' = t := V.live_apart hAF.nodup hb' hb
      subst ht
      simp only [beq_self_eq_true, if_true, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩

/-- Computable check that every index instance owned by row `b` (or its inline
elements) is empty. -/
def ownedIxsEmptyB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k =>
    (ownedObjsOfRow V t b (V.own k)).all fun o => (db.ix k o).isEmpty

theorem ownedIxsEmptyB_sound {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ db.live t)
    (h : ownedIxsEmptyB V db t b = true) :
    ∀ k o, OfRow b o → db.ix k o = [] := by
  obtain ⟨F, hAF⟩ := hA
  simp only [ownedIxsEmptyB, List.all_eq_true, List.mem_finRange, forall_const,
    List.isEmpty_iff] at h
  intro k o hof
  by_cases ho : V.Owner db k o
  · have hmem : o ∈ ownedObjsOfRow V t b (V.own k) :=
      (ownedObjsOfRow_iff V ⟨F, hAF⟩ hb (V.own k) o).mpr ⟨(owner_eq_ownerK V db k o).mp ho, hof⟩
    exact h k o hmem
  · exact hAF.empty k o ho

/-- Computable check that every `Tary` owned by row `b` (or its inline elements)
has no allocated block (`ablk = none`). Required by `poolDelete`, since
generated `Tpool.Delete` does not free `Tary` blocks. -/
def ownedTarysUnallocB (db : View.State V.np V.ni) (t : Fin V.np) (b : Nat) : Bool :=
  V.tarys.all fun cw =>
    (ownedObjsOfRow V t b cw.2).all fun o => (db.ablk cw.1 o).isNone

theorem ownedTarysUnallocB_sound {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) {t : Fin V.np} {b : Nat} (hb : b ∈ db.live t)
    (h : ownedTarysUnallocB V db t b = true) :
    ∀ c w o, (c, w) ∈ V.tarys → V.OwnerK db w o → OfRow b o → db.ablk c o = none := by
  simp only [ownedTarysUnallocB, List.all_eq_true, Option.isNone_iff_eq_none] at h
  intro c w o hcw ho hof
  exact h (c, w) hcw o ((ownedObjsOfRow_iff V hA hb w o).mpr ⟨ho, hof⟩)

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
  refine ⟨h1, fun hg b' e => ?_⟩
  cases e
  rcases h2 with h2 | ⟨hk, hkt⟩
  · exact absurd hg h2
  · refine ⟨hmem k hg, hk, ?_⟩
    rw [hkn]
    exact (V.ix k).kOk_of g st _ hkt (decKey_encScalarNat hne n)

/-- Computable `Fit` predicate on `View.State V.np V.ni`.
- For `Llist`, `Rbtree`, `ThashNu`, `Bheap` (`uniqKey = none ∧ getChk = false`):
  returns `true` unconditionally.
- For key-unique hash indexes (`Thash`, `Ohash`): checks that no row currently
  in `db.ix k o` shares the key of `b`.
- For singleton `Ptr` indexes (`getChk = true`): checks `db.ix k o = [] ∨ db.ix k o = [b]`. -/
def fitB (db : View.State V.np V.ni) (k : Fin V.ni) (o : Obj) (b : Nat) : Bool :=
  let sp := V.spec db k
  if sp.uniqKey.isNone && !sp.getChk then true
  else if sp.uniqKey.isSome then
    (db.ix k o).all fun r => V.key db k (rowP r) != V.key db k (rowP b)
  else
    (db.ix k o).isEmpty || db.ix k o == [b]

/-- Soundness contract of `fitB` for index `k`: under `V.Abs m db`, `fitB = true`
implies `(V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b)`. -/
def FitSound (k : Fin V.ni) : Prop :=
  ∀ {m : Mem} {db : View.State V.np V.ni} {o : Obj} {b : Nat},
    V.Abs m db → V.Owner db k o → b ∈ db.live (V.elem k) →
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

/-- Helper: key-uniqueness `fitB` soundness for any unique-key hash index
(`Thash` or `Ohash`) whose `Fit` is `∀ r ∈ v, decKey kt (rdP m r kf) ≠ decKey kt (rdP m q kf)`. -/
theorem fitSound_of_uniqKey {k : Fin V.ni} {kf : Ident} {kt : ScalarTy}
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
    simp only [fitB, hu db, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false,
      Option.isSome_some, if_true, List.all_eq_true, bne_iff_ne] at hfb
    exact hfb
  rw [hfit_iff]
  intro r hr heq
  obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hr
  have hrLive : rb ∈ db.live (V.elem k) := hAF.live k o rb hrb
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

end PreHelpers

end Amcc.View.GStore
