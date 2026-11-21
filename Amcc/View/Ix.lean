import Amcc.Gen.XrefIx
import Amcc.Gen.XrefBheap
import Amcc.Gen.XrefOhash
import Amcc.Gen.TpoolProof
import Amcc.Gen.EmptyProof
import Amcc.Gen.ThashRemove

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

/-- A scalar as a key. -/
def natOfV : Value → Nat
  | .u8 x => x.toNat
  | .u32 x => x.toNat
  | .u64 x => x.toNat
  | .bool b => if b then 1 else 0
  | _ => 0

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
  /-- Per-kind length bound for insert (the true bound of `(S key).Ok`). -/
  okBound : Nat → Prop := fun n => n + 3 < 2 ^ 29
  okBound_of_lt29 : ∀ n, n + 3 < 2 ^ 29 → okBound n
  okOfExact : ∀ key o v q, SepAll o q v → okBound v.length → (S key).Ok o (tv key v) q
  /-- Every represented view list is duplicate-free. -/
  rep_nodup : ∀ key m o v, (S key).Rep m o (tv key v) → v.Nodup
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
  /-- A row whose index fields hold these zeros (a new row) is ready, its key `0`. -/
  rz : List (Ident × Value)
  readyZero : ∀ key m q, (∀ x ∈ rz, rdP m q x.1 = some x.2) → key q = 0 → RReady key m q
  /-- An owner whose index fields hold these zeros (a new row) holds the empty index, with no blocks. -/
  oz : List (Ident × Value)
  repZero : ∀ key m o, (∀ x ∈ oz, rdP m o x.1 = some x.2) → (S key).Rep m o (tv key [])
  auxZero : ∀ m o, (∀ x ∈ oz, rdP m o x.1 = some x.2) → ∀ w, ¬ aux m o w
  /-- Only the members' keys matter to the representation, and only the row's to its readiness. -/
  rep_key : ∀ key key' m o v, (∀ a ∈ v, key a = key' a) → (S key).Rep m o (tv key v) → (S key').Rep m o (tv key' v)
  rready_key : ∀ key key' m q, key q = key' q → RReady key m q → RReady key' m q
  /-- A row outside the index stays ready when its key field is written with a key `n`. -/
  kOk : Ident → Value → Nat → Prop
  /-- The key field and its type (`none`: no key). -/
  kT : Option (Ident × ScalarTy)
  kOk_of : ∀ f st v, kT = some (f, st) → RbtreeC.decKey st (some v) = some (natOfV v) → kOk f v (natOfV v)
  rreadyWrite : ∀ key key' m q f v n, f ∈ rn → f ∉ wn → kOk f v n → key' q = n → RReady key m q →
    (rdP m q f).isSome → RReady key' (wrP m q f v) q
  /-- How many rows the instance at an owner holds without growing (read from the owner's fields). -/
  room : Mem → Path → Nat
  roomZ : Nat
  /-- The room when it is a constant (lists, trees: they never grow). -/
  roomC : Option Nat
  room_const : ∀ c, roomC = some c → ∀ m o, room m o = c
  room_reads : ∀ m m' o, (∀ f ∈ on, rdP m' o f = rdP m o f) → room m' o = room m o
  roomZero : ∀ m o, (∀ x ∈ oz, rdP m o x.1 = some x.2) → room m o = roomZ
  /-- With room, an insert returns, and the room is unchanged; so does a remove. -/
  insRoom : ∀ key m o v q d, m.Fresh → OwnerAt c o → (S key).Rep m o (tv key v) → RReady key m q →
    (S key).Ok o (tv key v) q → v.length + 1 ≤ room m o →
    ∃ m' r, callAt p (d + kIns) m (c.fn (S key).insOp) (argsV c o ++ [.ptr q]) = .ok (m', r) ∧ room m' o = room m o
  /-- True for indexes that never grow an auxiliary array (`Llist`, `Rbtree`). -/
  noGrow : Bool := false
  insNoGrow : noGrow = true → ∀ key m o v q d, m.Fresh → OwnerAt c o → (S key).Rep m o (tv key v) →
    RReady key m q → (S key).Ok o (tv key v) q →
    ∃ m' r, callAt p (d + kIns) m (c.fn (S key).insOp) (argsV c o ++ [.ptr q]) = .ok (m', r) ∧
      room m' o = room m o
  remRoom : ∀ key m m' o v q d, OwnerAt c o → (S key).Rep m o (tv key v) → q ∈ v →
    callAt p (d + kRem) m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m', none) → room m' o = room m o
  /-- Whether the reftype has `AbsReserve(n)`: room for `n` rows, by growing. -/
  absRsv : Bool
  absRsvSpec : absRsv = true → ∀ key m o v (n : UInt32) d, m.Fresh → OwnerAt c o → (S key).Rep m o (tv key v) →
    n.toNat ≤ 2 ^ 29 → v.length ≤ n.toNat →
    (∃ k r, callAt p d m (c.fn "AbsReserve") (argsV c o ++ [.u32 n]) = .error (.trap k) ∧ m.al.grant m.ah r = false) ∨
    ∃ m', callAt p d m (c.fn "AbsReserve") (argsV c o ++ [.u32 n]) = .ok (m', none) ∧
      (S key).Rep m' o (tv key v) ∧ n.toNat ≤ room m' o ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (· ∈ v) wn w ∨ aux m o w) m m' ∧
      ∀ w, aux m' o w → aux m o w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩
  /-- Whether the reftype has `Reserve(1)`: room for one more row, by growing (the heaps). -/
  rsv1 : Bool
  rsv1Spec : rsv1 = true → ∀ key m o v d, m.Fresh → OwnerAt c o → (S key).Rep m o (tv key v) →
    v.length + 1 ≤ 2 ^ 29 →
    (∃ k r, callAt p d m (c.fn "Reserve") (argsV c o ++ [.u32 (UInt32.ofNat 1)]) = .error (.trap k) ∧
      m.al.grant m.ah r = false) ∨
    ∃ m', callAt p d m (c.fn "Reserve") (argsV c o ++ [.u32 (UInt32.ofNat 1)]) = .ok (m', none) ∧
      (S key).Rep m' o (tv key v) ∧ v.length + 1 ≤ room m' o ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (· ∈ v) wn w ∨ aux m o w) m m' ∧
      ∀ w, aux m' o w → aux m o w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩
  /-- The owner field holding the count, and the one holding the room, when there is one. -/
  cntF : Option Ident
  cntRead : ∀ key m o v f, cntF = some f → (S key).Rep m o (tv key v) →
    rdP m o f = some (.u32 (UInt32.ofNat v.length))
  roomF : Option Ident
  roomRead : ∀ key m o v f, roomF = some f → (S key).Rep m o (tv key v) →
    rdP m o f = some (.u32 (UInt32.ofNat (room m o)))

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
  okBound _ := True
  okBound_of_lt29 _ _ := trivial
  okOfExact _ o v q h _ := fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all)
  rep_nodup _ _ _ _ hr := by obtain ⟨_, hc, _, _⟩ := hr; exact hc.nodup
  rready_reads _ m m' q h hag := lready_reads c q m m' hag h
  rz := [(nextF c, .null), (prevF c, .null), (inF c, .bool false)]
  readyZero _ m q h _ := ⟨⟨none, none, false⟩, ⟨h (nextF c, .null) (by simp), h (prevF c, .null) (by simp),
    h (inF c, .bool false) (by simp)⟩, rfl⟩
  oz := (Empty.llistZ c).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.Llist.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero _ _ _ _ h := h
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk _ _ _ := False
  kT := none
  kOk_of _ _ _ h := by cases h
  rreadyWrite _ _ _ _ _ _ _ _ _ h := h.elim
  room _ _ := 2 ^ 29
  roomZ := 2 ^ 29
  roomC := some (2 ^ 29)
  room_const _ h _ _ := by cases h; rfl
  room_reads _ _ _ _ := rfl
  roomZero _ _ _ := rfl
  insRoom _ m o v q d _ hown hr hrdy hsep _ := by
    obtain ⟨k, hk, hkf⟩ := hrdy
    have hq : q ∉ v := fun h => by
      have h1 := llist_flag_of_rep c hr h
      have h2 : rdP m q (c.xfN "in") = some (.bool k.inl) := hk.2.2
      rw [hkf] at h2; rw [h1] at h2; cases h2
    obtain ⟨m', hcall, -, -⟩ := rep_insert hv hlkI hown hr hq hk hkf hsep (d + 0)
    exact ⟨m', _, hcall, rfl⟩
  noGrow := true
  insNoGrow _ _ m o v q d _ hown hr hrdy hsep := by
    obtain ⟨k, hk, hkf⟩ := hrdy
    have hq : q ∉ v := fun h => by
      have h1 := llist_flag_of_rep c hr h
      have h2 : rdP m q (c.xfN "in") = some (.bool k.inl) := hk.2.2
      rw [hkf] at h2; rw [h1] at h2; cases h2
    obtain ⟨m', hcall, -, -⟩ := rep_insert hv hlkI hown hr hq hk hkf hsep (d + 0)
    exact ⟨m', _, hcall, rfl⟩
  remRoom _ _ _ _ _ _ _ _ _ _ _ := rfl
  absRsv := false
  absRsvSpec h := by cases h
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some (c.pfN "n")
  cntRead _ m o v f hf hr := by
    cases hf
    obtain ⟨st, hc, he, -⟩ := hr
    rw [he.1.2.2, ← vlens_par, hc.count]
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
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
def rbtreeV (p : Program) (hv : t.Valid) (hok' : TreeNamesOk p t) (hkz : decKey t.kt (some (zval t.kt)) = some 0)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c)) : VIx p t.c where
  S key := rbtreeIx t p key hv hok' hlkII hlkI hlkRI hlkR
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
  okBound n := n + 2 < 2 ^ 32
  okBound_of_lt29 _ h := by omega
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  rep_nodup _ _ _ _ hr := by
    obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -, -, -⟩ := hr.1
    simp only [if_true] at e
    exact e ▸ htr.nodup
  rready_reads _ m m' q := by
    rintro ⟨hn, hP, hQ, hI, hk⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    have hnd := node_reads t hR
    refine ⟨by rw [hnd]; exact hn, ?_, ?_, ?_, by rw [Xref.keyOf_congr t hnd]; exact hk⟩
    · rw [hR _ (by simp [Tr.rowFields])]; exact hP
    · rw [hR _ (by simp [Tr.rowFields])]; exact hQ
    · rw [hR _ (by simp [Tr.rowFields])]; exact hI
  rz := [(t.key, zval t.kt), (t.left, .null), (t.right, .null), (t.parent, .null), (t.red, .bool false),
    (t.next, .null), (t.prev, .null), (t.inl, .bool false)]
  readyZero key m q h hk := by
    have hn : node t m q = some ⟨0, none, none, none, false⟩ := by
      unfold node
      rw [h (t.key, zval t.kt) (by simp), h (t.left, .null) (by simp), h (t.right, .null) (by simp), h (t.parent, .null) (by simp),
        h (t.red, .bool false) (by simp), hkz]
      rfl
    refine ⟨⟨_, hn⟩, ⟨none, h (t.next, .null) (by simp)⟩, ⟨none, h (t.prev, .null) (by simp)⟩, h (t.inl, .bool false) (by simp), ?_⟩
    simp [Rbtree.Tree.keyOf, hn, hk]
  oz := (Empty.rbtreeZ t).map (fun x => (x.1, x.2.val))
  repZero _ m o h := ⟨Empty.Tr.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx)), by simp, by decide⟩
  auxZero _ _ _ _ h := h
  rep_key _ _ _ _ _ hk h := ⟨h.1, fun a ha => (h.2.1 a ha).trans (hk a ha), h.2.2⟩
  rready_key _ _ _ _ hk h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hk⟩
  kOk f v n := f = t.key ∧ decKey t.kt (some v) = some n
  kT := some (t.key, t.kt)
  kOk_of _ _ _ h hd := by cases h; exact ⟨rfl, hd⟩
  rreadyWrite key key' m q f v n hf hw hk hn hr hrd := by
    obtain ⟨rfl, hd⟩ := hk
    obtain ⟨⟨nq, hnq⟩, hP, hQ, hI, -⟩ := hr
    have hR : ∀ g ∈ t.wFields, rdP (wrP m q t.key v) q g = rdP m q g := fun g hg =>
      rdP_wrP_fld m q (fun e => hw (by rw [← e]; exact hg)) v
    have hK : rdP (wrP m q t.key v) q t.key = some v := rdP_wrP_self hrd v
    obtain ⟨nq', hn', hk'⟩ : ∃ nq', node t (wrP m q t.key v) q = some nq' ∧ nq'.key = n := by
      unfold node at hnq ⊢
      rw [hK, hd, hR _ (by simp [Tr.wFields]), hR _ (by simp [Tr.wFields]), hR _ (by simp [Tr.wFields]),
        hR _ (by simp [Tr.wFields])]
      split at hnq
      · rename_i k l r pa b h1 h2 h3 h4 h5
        rw [h2, h3, h4, h5]; exact ⟨_, rfl, rfl⟩
      · cases hnq
    refine ⟨⟨_, hn'⟩, by rw [hR _ (by simp [Tr.wFields])]; exact hP, by rw [hR _ (by simp [Tr.wFields])]; exact hQ,
      by rw [hR _ (by simp [Tr.wFields])]; exact hI, ?_⟩
    simp [Rbtree.Tree.keyOf, hn', hk', hn]
  room _ _ := 2 ^ 29
  roomZ := 2 ^ 29
  roomC := some (2 ^ 29)
  room_const _ h _ _ := by cases h; rfl
  room_reads _ _ _ _ := rfl
  roomZero _ _ _ := rfl
  insRoom key m o v q d _ hown hr hrdy hok _ := by
    obtain ⟨hr, -, -⟩ := hr
    obtain ⟨⟨nq, hnq⟩, hP, hQ, hI, -⟩ := hrdy
    obtain ⟨hsep, hc⟩ := hok
    have hq : q ∉ v := fun h => by have := hr.flag h; rw [hI] at this; cases this
    obtain ⟨m', hcall, -, -⟩ := rep_insert hv hok' hlkII hlkI hown hr hq hsep hnq hP hQ hI hc d
    exact ⟨m', _, hcall, rfl⟩
  noGrow := true
  insNoGrow _ key m o v q d _ hown hr hrdy hok := by
    obtain ⟨hr, -, -⟩ := hr
    obtain ⟨⟨nq, hnq⟩, hP, hQ, hI, -⟩ := hrdy
    obtain ⟨hsep, hc⟩ := hok
    have hq : q ∉ v := fun h => by have := hr.flag h; rw [hI] at this; cases this
    obtain ⟨m', hcall, -, -⟩ := rep_insert hv hok' hlkII hlkI hown hr hq hsep hnq hP hQ hI hc d
    exact ⟨m', _, hcall, rfl⟩
  remRoom _ _ _ _ _ _ _ _ _ _ _ := rfl
  absRsv := false
  absRsvSpec h := by cases h
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some t.cnt
  cntRead _ m o v f hf hr := by cases hf; exact hr.1.cnt
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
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
def thashV (p : Program) (hv : t.Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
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
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by obtain ⟨_, _, _, _, _, _, hnd, -⟩ := hr; exact hnd
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, h3, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    exact ⟨by rw [hR _ (by simp [Th.rowFields])]; exact h1, by rw [hR _ (by simp [Th.rowFields])]; exact h2,
      by rw [hR _ (by simp [Th.rowFields])]; exact h3, kv, by rw [hR _ (by simp [Th.rowFields])]; exact h4, h5⟩
  rz := [(t.inl, .bool false), (t.nx, .null), (t.hv, .u32 0), (t.key, zval t.kt)]
  readyZero _ m q h _ := ⟨h (t.inl, .bool false) (by simp), by rw [h (t.nx, .null) (by simp)]; rfl,
    by rw [h (t.hv, .u32 0) (by simp)]; rfl, _, h (t.key, zval t.kt) (by simp), by rw [hkz]; rfl⟩
  oz := (Empty.thashZ t).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.Th.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h (t.bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.bE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk f v n := f = t.key ∧ RbtreeC.decKey t.kt (some v) = some n
  kT := some (t.key, t.kt)
  kOk_of _ _ _ h hd := by cases h; exact ⟨rfl, hd⟩
  rreadyWrite key key' m q f v n hf hw hk hn hr hrd := by
    obtain ⟨rfl, hd⟩ := hk
    obtain ⟨h1, h2, h3, -⟩ := hr
    have hR : ∀ g ∈ t.wFields, rdP (wrP m q t.key v) q g = rdP m q g := fun g hg =>
      rdP_wrP_fld m q (fun e => hw (by rw [← e]; exact hg)) v
    exact ⟨by rw [hR _ (by simp [Th.wFields])]; exact h1, by rw [hR _ (by simp [Th.wFields])]; exact h2,
      by rw [hR _ (by simp [Th.wFields])]; exact h3, v, rdP_wrP_self hrd v, by rw [hd]; rfl⟩
  room m o := match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h t.bN (by simp [Th.parFields])]
  roomZero m o h := by
    rw [h (t.bN, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.bN, Empty.Z.zero)) (by simp [Empty.thashZ]))]; rfl
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o t.bN with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next nb =>
      obtain ⟨m', w, hc, -, -, -, -, hbn⟩ := t.insertMaybe_reserved hv hlkI hlkH hlkR hlkA hown hr hf
        (thash_not_mem t hr hrdy.1) hrdy hsep hcap hb hroom d
      exact ⟨m', _, hc, by simp only [hbn, hb]⟩
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, -, -, -, -, hbn⟩ := t.remove_spec hv hlkD hown hr hq d
    rw [Nat.add_zero] at hc; rw [hc] at hc'; cases hc'
    simp only [hbn]
  absRsv := true
  absRsvSpec _ _ m o v n d hf hown hr hn hvn := by
    rcases t.absReserve_spec hv hlkA hown hr hf n (by omega) d with ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨nb, hnb, hle, hnb30⟩, hpw, haux, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show n.toNat ≤ (match rdP m' o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
        simp only [hnb]
        rw [Tary.u32_toNat (show nb < 2 ^ 32 by omega)]; exact hle
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases haux b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some t.cnt
  cntRead _ m o v f hf hr := by cases hf; obtain ⟨_, _, _, h, -⟩ := hr; exact h
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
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

/-! ## The chained `Thash`, `unique:N`, scalar key (card `thash-g-ixspec`) -/

section thashNu
open Amcc.Gen.ThashC

variable (t : Th)

/-- The chained `Thash` with `unique:N` (`Th.toGU false`): an insert puts the
row first, whatever the keys of the rows in. -/
def thashNuV (p : Program) (hv : (t.toGU false).Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c)) : VIx p t.c where
  S _ := Xref.thashNuIx (t.toGU false) p hv rfl hlkI (t.hashCodeU false hlkH) hlkR hlkA hlkD
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := (t.toGU false).Ready m q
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
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by obtain ⟨_, _, _, _, _, _, hnd, -⟩ := hr; exact hnd
  rready_reads _ m m' q h hag :=
    Xref.thashG_ready_reads (t.toGU false) h (fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩)
  rz := [(t.inl, .bool false), (t.nx, .null), (t.hv, .u32 0), (t.key, zval t.kt)]
  readyZero _ m q h _ := ⟨h (t.inl, .bool false) (by simp),
    by show (rdP m q t.nx).isSome; rw [h (t.nx, .null) (by simp)]; rfl,
    by show (rdP m q t.hv).isSome; rw [h (t.hv, .u32 0) (by simp)]; rfl,
    by show (RbtreeC.decKey t.kt (rdP m q t.key)).isSome; rw [h (t.key, zval t.kt) (by simp), hkz]; rfl⟩
  oz := (Empty.thashGZ (t.toGU false)).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.G.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h ((t.toGU false).bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((t.toGU false).bE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk f v n := f = t.key ∧ RbtreeC.decKey t.kt (some v) = some n
  kT := some (t.key, t.kt)
  kOk_of _ _ _ h hd := by cases h; exact ⟨rfl, hd⟩
  rreadyWrite key key' m q f v n hf hw hk hn hr hrd := by
    obtain ⟨rfl, hd⟩ := hk
    obtain ⟨h1, h2, h3, -⟩ := hr
    have hR : ∀ g ∈ (t.toGU false).wFields, rdP (wrP m q t.key v) q g = rdP m q g := fun g hg =>
      rdP_wrP_fld m q (fun e => hw (by rw [← e]; exact hg)) v
    exact ⟨by rw [hR _ (by simp [G.wFields])]; exact h1, by rw [hR _ (by simp [G.wFields])]; exact h2,
      by rw [hR _ (by simp [G.wFields])]; exact h3,
      by show (RbtreeC.decKey t.kt (rdP (wrP m q t.key v) q t.key)).isSome; rw [rdP_wrP_self hrd v, hd]; rfl⟩
  room m o := match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h t.bN (by simp [G.parFields, Th.toGU])]
  roomZero m o h := by
    rw [h (t.bN, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.bN, Empty.Z.zero)) (by simp [Empty.thashGZ, Th.toGU]))]; rfl
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o t.bN with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next nb =>
      obtain ⟨m', hc, -, -, hbn⟩ := (t.toGU false).insertMaybeNu_reserved hv rfl hlkI (t.hashCodeU false hlkH)
        hlkR hlkA hown hr hf (Xref.thashG_not_mem (t.toGU false) hr hrdy.1) hrdy hsep hcap hb hroom d
      exact ⟨m', _, hc, by simp only [show (t.toGU false).bN = t.bN from rfl] at hbn; simp only [hbn, hb]⟩
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, -, -, -, -, hbn⟩ := (t.toGU false).remove_spec hv hlkD hown hr hq d
    change callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = _ at hc'
    rw [Nat.add_zero] at hc; rw [hc] at hc'; cases hc'
    simp only [show (t.toGU false).bN = t.bN from rfl] at hbn
    simp only [hbn]
  absRsv := true
  absRsvSpec _ _ m o v n d hf hown hr hn hvn := by
    rcases (t.toGU false).absReserve_spec hv hlkA hown hr hf n (by omega) d with
      ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨nb, hnb, hle, hnb30⟩, hpw, haux, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show n.toNat ≤ (match rdP m' o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
        simp only [show (t.toGU false).bN = t.bN from rfl] at hnb
        simp only [hnb]
        rw [Tary.u32_toNat (show nb < 2 ^ 32 by omega)]; exact hle
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases haux b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some t.cnt
  cntRead _ m o v f hf hr := by cases hf; obtain ⟨_, _, _, h, -⟩ := hr; exact h
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
  on := (t.toGU false).parFields
  wn := (t.toGU false).wFields
  rn := (t.toGU false).rowFields
  auxF := []
  aux := (t.toGU false).blkW
  kIns := 2
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end thashNu

section ohash
open Amcc.Gen.OhashC

variable (t : Oh)

/-- The open `Thash`: an insert puts the row first. -/
def ohashV (p : Program) (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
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
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by
    obtain ⟨_, _, _, _, _, _, hp, -⟩ := hr
    exact hp.imp (fun h e => h (by rw [e]))
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    exact ⟨by rw [hR _ (by simp [Oh.rowFields])]; exact h1, by rw [hR _ (by simp [Oh.rowFields])]; exact h2,
      kv, by rw [hR _ (by simp [Oh.rowFields])]; exact h4, h5⟩
  rz := [(t.inl, .bool false), (t.hv, .u32 0), (t.key, zval t.kt)]
  readyZero _ m q h _ := ⟨h (t.inl, .bool false) (by simp), by rw [h (t.hv, .u32 0) (by simp)]; rfl,
    _, h (t.key, zval t.kt) (by simp), by rw [hkz]; rfl⟩
  oz := (Empty.ohashZ t).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.Oh.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h (t.sE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.sE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk f v n := f = t.key ∧ RbtreeC.decKey t.kt (some v) = some n
  kT := some (t.key, t.kt)
  kOk_of _ _ _ h hd := by cases h; exact ⟨rfl, hd⟩
  rreadyWrite key key' m q f v n hf hw hk hn hr hrd := by
    obtain ⟨rfl, hd⟩ := hk
    obtain ⟨h1, h2, -⟩ := hr
    have hR : ∀ g ∈ t.wFields, rdP (wrP m q t.key v) q g = rdP m q g := fun g hg =>
      rdP_wrP_fld m q (fun e => hw (by rw [← e]; exact hg)) v
    exact ⟨by rw [hR _ (by simp [Oh.wFields])]; exact h1, by rw [hR _ (by simp [Oh.wFields])]; exact h2,
      v, rdP_wrP_self hrd v, by rw [hd]; rfl⟩
  room m o := match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h t.sN (by simp [Oh.parFields])]
  roomZero m o h := by
    rw [h (t.sN, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.sN, Empty.Z.zero)) (by simp [Empty.ohashZ]))]; rfl
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o t.sN with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next S =>
      obtain ⟨m', w, hc, -, -, -, -, hsn⟩ := t.insertMaybe_reserved hv hlkI hlkH hlkR hlkA hz hown hr hf
        (ohash_not_mem t hr hrdy.1) hrdy hsep hcap hb (by omega) d
      exact ⟨m', _, hc, by simp only [hsn, hb]⟩
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, -, hsn, -, -⟩ := t.remove_spec hv hlkD hown hr hq d
    rw [Nat.add_zero] at hc; rw [hc] at hc'; cases hc'
    simp only [hsn]
  absRsv := true
  absRsvSpec _ _ m o v n d hf hown hr hn hvn := by
    rcases t.absReserve_spec hv hlkA hz hown hr hf n hn hvn d with ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨S, hS, hle, hS30⟩, hpw, -, haux, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show n.toNat ≤ (match rdP m' o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
        simp only [hS]
        rw [Tary.u32_toNat (show S < 2 ^ 32 by omega)]
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hle)
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases haux b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some t.cnt
  cntRead _ m o v f hf hr := by cases hf; obtain ⟨_, _, _, h, -⟩ := hr; exact h
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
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
def bheapV (p : Program) (hv : t.Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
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
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by
    obtain ⟨_, _, _, _, _, _, _, hperm, hnd, -⟩ := hr
    exact hperm.nodup_iff.mp hnd
  rready_reads _ m m' q := by
    rintro ⟨h1, h2, h3⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
    refine ⟨by rw [hR _ (by simp [Bh.rowFields])]; exact h1, by rw [hR _ (by simp [Bh.rowFields])]; exact h2, ?_⟩
    unfold Bh.keyN; rw [hR _ (by simp [Bh.rowFields])]; exact h3
  rz := [(t.inl, .bool false), (t.ix, .u32 0), (t.key, zval t.kt)]
  readyZero _ m q h _ := ⟨h (t.inl, .bool false) (by simp), by rw [h (t.ix, .u32 0) (by simp)]; rfl,
    by unfold Bh.keyN; rw [h (t.key, zval t.kt) (by simp), hkz]; rfl⟩
  oz := (Empty.bheapZ t).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.Bh.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h (t.eE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.eE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk f v n := f = t.key ∧ RbtreeC.decKey t.kt (some v) = some n
  kT := some (t.key, t.kt)
  kOk_of _ _ _ h hd := by cases h; exact ⟨rfl, hd⟩
  rreadyWrite key key' m q f v n hf hw hk hn hr hrd := by
    obtain ⟨rfl, hd⟩ := hk
    obtain ⟨h1, h2, -⟩ := hr
    have hR : ∀ g ∈ t.wFields, rdP (wrP m q t.key v) q g = rdP m q g := fun g hg =>
      rdP_wrP_fld m q (fun e => hw (by rw [← e]; exact hg)) v
    refine ⟨by rw [hR _ (by simp [Bh.wFields])]; exact h1, by rw [hR _ (by simp [Bh.wFields])]; exact h2, ?_⟩
    unfold Bh.keyN; rw [rdP_wrP_self hrd v, hd]; rfl
  room m o := match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h t.mX (by simp [Bh.parFields])]
  roomZero m o h := by
    rw [h (t.mX, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := (t.mX, Empty.Z.zero)) (by simp [Empty.bheapZ]))]; rfl
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o t.mX with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next x =>
      obtain ⟨m', hc, -, -, -, hmx⟩ := t.insert_reserved hv hlkI hlkR hlkU hown hr hf
        (bheap_not_mem t hr hrdy.1) hrdy hsep hcap hb hroom d
      exact ⟨m', _, hc, by simp only [hmx, hb]⟩
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, -, -, hmx, -⟩ := t.remove_spec hv hlkM hlkU hlkD hown hr hq d
    rw [hc] at hc'; cases hc'
    simp only [hmx]
  absRsv := false
  absRsvSpec h := by cases h
  rsv1 := true
  rsv1Spec _ _ m o v d hf hown hr hn := by
    rcases t.reserve_spec hv hlkR hown hr hf 1 hn d with ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨mx, hmx, hle, hmx30⟩, hpw, -, heE, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show v.length + 1 ≤ (match rdP m' o t.mX with | some (.u32 x) => x.toNat | _ => 0)
        simp only [hmx]
        rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
        exact hle (by decide)
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases heE b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  cntF := some t.nN
  cntRead _ m o v f hf hr := by
    cases hf
    obtain ⟨hs, mx, hnN, -, -, -, -, hperm, -⟩ := hr
    rw [hnN, hperm.length_eq]
  roomF := some t.mX
  roomRead _ m o v f hf hr := by
    cases hf
    obtain ⟨hs, mx, -, hmX, -, -, hmx30, -⟩ := hr
    simp only [hmX]
    rw [UInt32.ofNat_toNat]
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
