import Amcc.Gen.XrefIx
import Amcc.Gen.XrefBheap
import Amcc.Gen.XrefOhash
import Amcc.Gen.TpoolProof

/-!
# An index, for the view

Every index reftype gives its `IxSpec` (`Gen/XrefIx.lean`, `XrefBheap`,
`XrefOhash`). The view needs one more thing from it: that its view is a list
of rows, read by membership, and that a row's readiness does not depend on
the owner or the view. `VIx` packs a reftype's `IxSpec`, as a function of the
rows' keys (only an `Rbtree`'s depends on them), with those facts. In every
instance they hold by `rfl`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

/-- An ordered insert commutes with renaming the rows. -/
theorem insertBy_map {α β : Type} (f : α → β) (key : β → Nat) (ws : Bool) (l : α) :
    ∀ xs : List α, (Rbtree.Side.insertBy key ws (f l) (xs.map f)) =
      (Rbtree.Side.insertBy (key ∘ f) ws l xs).map f
  | [] => rfl
  | x :: rest => by
    simp only [List.map_cons, Rbtree.Side.insertBy, Function.comp]
    split <;> simp [insertBy_map f key ws l rest]

/-- The owner, the row and the view's rows, pairwise the same object or disjoint. -/
def SepAll (o q : Path) (v : List Path) : Prop :=
  ∀ x y, (x = o ∨ x = q ∨ x ∈ v) → (y = o ∨ y = q ∨ y ∈ v) → Sep x y

/-- **An index, for the view.** -/
structure VIx (p : Program) (c : FieldCtx) where
  S : (Path → Nat) → IxSpec p c
  /-- The view as the spec's. -/
  tv : ∀ key, List Path → (S key).V
  /-- What an insert makes of the list. -/
  insL : (Path → Nat) → List Path → Path → List Path
  /-- A row ready to go in, whatever the owner and the view. -/
  RReady : (Path → Nat) → Mem → Path → Prop
  mem_tv : ∀ key v q, (S key).mem (tv key v) q ↔ q ∈ v
  rows_tv : ∀ key v q, (S key).rows (tv key v) q ↔ q ∈ v
  ins_tv : ∀ key v q, (S key).ins (tv key v) q = tv key (insL key v q)
  del_tv : ∀ key v q, (S key).del (tv key v) q = tv key (v.erase q)
  ready_tv : ∀ key m o v q, (S key).Ready m o (tv key v) q ↔ RReady key m q
  mem_insL : ∀ key v q x, x ∈ insL key v q ↔ x = q ∨ x ∈ v
  /-- The insert on row numbers. -/
  insN : (Path → Nat) → List Nat → Nat → List Nat
  insN_map : ∀ key v b, (insN key v b).map rowP = insL key (v.map rowP) (rowP b)
  /-- What an insert needs, from separation and a size bound. -/
  okOf : ∀ key o v q, SepAll o q v → v.length + 3 < 2 ^ 29 → (S key).Ok o (tv key v) q
  /-- Readiness reads the row's own names only. -/
  rready_reads : ∀ key m m' q, RReady key m q →
    (∀ r, NameFp (· = q) ((S key).rn) r → readMem m' r = readMem m r) → RReady key m' q
  /-- Its names, blocks and depths do not depend on the keys. -/
  on : List Ident
  wn : List Ident
  rn : List Ident
  auxF : List Ident
  aux : Mem → Path → Path → Prop
  kIns : Nat
  kRem : Nat
  on_eq : ∀ key, (S key).on = on
  wn_eq : ∀ key, (S key).wn = wn
  rn_eq : ∀ key, (S key).rn = rn
  auxF_eq : ∀ key, (S key).auxF = auxF
  aux_eq : ∀ key, (S key).aux = aux
  kIns_eq : ∀ key, (S key).kIns = kIns
  kRem_eq : ∀ key, (S key).kRem = kRem

section llist
open Amcc.Gen.Llist

variable (c : FieldCtx)

/-- `Llist`: an insert appends. -/
def llistV (p : Program) (hv : Valid c) (hlkI : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (removeDef c)) : VIx p c where
  S _ := llistIx c p hv hlkI hlkR
  tv _ v := v
  insL _ v q := v ++ [q]
  RReady _ m q := LReady c m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ v q x := by simp [or_comm]
  insN _ v b := v ++ [b]
  insN_map _ _ _ := by simp
  okOf _ o v q h _ := fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all)
  rready_reads _ m m' q h hag := lready_reads c q m m' hag h
  on := ownerNames c
  wn := rowNames c
  rn := rowNames c
  auxF := []
  aux _ _ _ := False
  kIns := 0
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end llist

section rbtree
open Amcc.Gen.RbtreeC Amcc.Gen.Rbtree
open Amcc.Gen.Rbtree.Side (insertBy mem_insertBy)

variable (t : Tr)

/-- `Rbtree`: an insert places the row after the equal keys. -/
def rbtreeV (p : Program) (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c)) : VIx p t.c where
  S key := rbtreeIx t p key hv hok hlkII hlkI hlkRI hlkR
  tv _ v := v
  insL key v q := insertBy key true q v
  RReady key m q := RReady t key m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := mem_insertBy
  insN key v b := insertBy (key ∘ rowP) true b v
  insN_map key v b := (insertBy_map rowP key true b v).symm
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), by omega⟩
  rready_reads _ m m' q := by
    rintro ⟨hn, hP, hQ, hI, hk⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    have hnd := node_reads t hR
    refine ⟨by rw [hnd]; exact hn, ?_, ?_, ?_, by rw [Xref.keyOf_congr t hnd]; exact hk⟩
    · rw [hR _ (by simp [Tr.rowFields])]; exact hP
    · rw [hR _ (by simp [Tr.rowFields])]; exact hQ
    · rw [hR _ (by simp [Tr.rowFields])]; exact hI
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  auxF := []
  aux _ _ _ := False
  kIns := 3
  kRem := 4
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end rbtree

section thash
open Amcc.Gen.ThashC

variable (t : Th)

/-- The chained `Thash`: an insert puts the row first. -/
def thashV (p : Program) (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c)) : VIx p t.c where
  S _ := thashIx t p hv hlkI hlkH hlkR hlkA hlkF hlkD
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := t.Ready m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := List.mem_cons
  insN _ v b := b :: v
  insN_map _ _ _ := rfl
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, h3, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    exact ⟨by rw [hR _ (by simp [Th.rowFields])]; exact h1, by rw [hR _ (by simp [Th.rowFields])]; exact h2,
      by rw [hR _ (by simp [Th.rowFields])]; exact h3, kv, by rw [hR _ (by simp [Th.rowFields])]; exact h4, h5⟩
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  auxF := []
  aux := t.blkW
  kIns := 2
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end thash

section ohash
open Amcc.Gen.OhashC

variable (t : Oh)

/-- The open `Thash`: an insert puts the row first. -/
def ohashV (p : Program) (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c)) : VIx p t.c where
  S _ := ohashIx t p hv hsa hz hlkI hlkH hlkR hlkA hlkF hlkD
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := t.Ready m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := List.mem_cons
  insN _ v b := b :: v
  insN_map _ _ _ := rfl
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    exact ⟨by rw [hR _ (by simp [Oh.rowFields])]; exact h1, by rw [hR _ (by simp [Oh.rowFields])]; exact h2,
      kv, by rw [hR _ (by simp [Oh.rowFields])]; exact h4, h5⟩
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  auxF := slotNames
  aux := t.blkW
  kIns := 2
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end ohash

section bheap
open Amcc.Gen.BheapC

variable (t : Bh)

/-- `Bheap`: an insert puts the row first (the view is a multiset). -/
def bheapV (p : Program) (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c)) : VIx p t.c where
  S _ := bheapIx t p hv hlkI hlkR hlkU hlkD hlkM
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := t.Ready m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := List.mem_cons
  insN _ v b := b :: v
  insN_map _ _ _ := rfl
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, h3⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    refine ⟨by rw [hR _ (by simp [Bh.rowFields])]; exact h1, by rw [hR _ (by simp [Bh.rowFields])]; exact h2, ?_⟩
    unfold Bh.keyN; rw [hR _ (by simp [Bh.rowFields])]; exact h3
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  auxF := []
  aux := t.blkW
  kIns := 1
  kRem := 1
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end bheap

end Amcc.View
