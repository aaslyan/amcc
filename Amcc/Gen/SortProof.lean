import Amcc.Gen.Sort
import Amcc.Gen.SortModel
import Amcc.Gen.CcmpProof
import Amcc.Gen.PtraryProof

/-!
# Sorting a `Ptrary`: the call specifications (card `t5c`)

The array of a sorted `Ptrary` (`Amcc/Gen/Sort.lean`) holds the rows `A`
(`PtraryC.Pa.Rep`); each row's sort field reads its key `κ r` (`Keys`).
The sorts write the block alone and leave it holding `sortL κ A`
(`Amcc/Gen/SortModel.lean`: a permutation of `A`, sorted by `κ`):

* `insertionSort_spec` (`InsertionSort`, `HeapSort`, `QuickSort`: one body)
  and `intInsertionSort_spec` (`IntInsertionSort(elems, n)` on a block);
* `sortedQ_spec`: `SortedQ` answers `Sorted κ A`;
* `swap_spec`, `rotleft_spec`: the two (three) elements exchanged;
* `lt_spec`: `Lt` compares the keys.

The rows are not written, so every row's key, and every other path outside
the block, reads as before (`PWrites`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Sort

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.PtraryC (Arr ex_mono)
open Amcc.Gen.Bitfld (ofN fbits)
open Amcc.Gen.Ccmp (ev_fv u64_lt lt64)
open Amcc.Gen.BheapC.Bh (toNat_ofNat)

variable (s : St) (κ : Path → Nat)

/-- Every row of `A` reads its key `κ r` in its sort field. -/
def Keys (m : Mem) (A : List Path) : Prop :=
  ∀ r ∈ A, rdP m r s.key = some (ofN s.kt (κ r)) ∧ κ r < 2 ^ fbits s.kt

/-- What a sort writes: the block. -/
def BlkW (b : Nat) (w : Path) : Prop := w = ⟨.blk b, []⟩

variable {s κ}

/-! ## The block -/

theorem arr_vs {m : Mem} {b L : Nat} {l : List Path} (h : Arr m b L l) :
    ∃ vs, m.hp.get? b = some (.arr vs) ∧ vs.length = L ∧ (∀ v ∈ vs, IsPtrV v) ∧ l.length ≤ L ∧
      ∀ i (h : i < l.length), vs[i]? = some (.ptr l[i]) := by
  obtain ⟨vs, h1, h2⟩ := h
  exact ⟨vs, by rw [← ThashC.readMem_root]; exact h1, h2⟩

/-- **One element of the block written.** -/
theorem arr_set {m : Mem} {b L : Nat} {l : List Path} {vs : List Value} (h : Arr m b L l)
    (hb : m.hp.get? b = some (.arr vs)) {i : Nat} (hi : i < l.length) (q : Path) :
    Arr (wrA m b vs i (.ptr q)) b L (l.set i q) := by
  obtain ⟨vs', hb', hl, hp, hL, he⟩ := arr_vs h
  rw [hb] at hb'; cases hb'
  refine ⟨vs.set i (.ptr q), BheapC.Bh.readMem_wrA_self (by rw [ThashC.readMem_root]; exact hb) _ _, by simp [hl],
    fun v hv => ?_, by simp [hL], fun k hk => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hv with h | rfl
    · exact hp v h
    · trivial
  · simp only [List.length_set] at hk
    by_cases e : k = i
    · subst e; rw [List.getElem?_set_self (by omega)]; simp
    · rw [List.getElem?_set_ne (Ne.symm e), List.getElem_set_ne (Ne.symm e)]; exact he k hk

theorem swapAt_set : ∀ (l : List Path) (j : Nat) (h : j + 1 < l.length),
    swapAt l j = (l.set j l[j + 1]).set (j + 1) l[j]
  | a :: b :: l, 0, _ => rfl
  | a :: l, j + 1, h => by
    simp only [List.length_cons] at h
    cases l with
    | nil => simp at h
    | cons b l =>
      show a :: swapAt (b :: l) j = _
      rw [swapAt_set (b :: l) j (by simpa using h)]
      rfl

/-- The block's rows are none of `A`'s: a readable field is not in a block of pointers. -/
theorem root_ne {m : Mem} {b L : Nat} {A : List Path} (hA : Arr m b L A) (hk : Keys s κ m A) {r : Path}
    (hr : r ∈ A) : r.root ≠ .blk b := by
  obtain ⟨vs, h1, -, hp, -⟩ := hA
  exact fld_not_ptrarr h1 hp (f := s.key) (by show (rdP m r s.key).isSome; rw [(hk r hr).1]; rfl)

/-- The sort's state: block `b` holds `l`, a permutation of `A`, and only
the block was written since `m`. -/
def Inv (m : Mem) (b L : Nat) (A : List Path) (M : Mem) (l : List Path) : Prop :=
  Arr M b L l ∧ l.Perm A ∧ PWrites (BlkW b) m M

theorem key_M {m M : Mem} {b L : Nat} {A l : List Path} (hA : Arr m b L A) (hk : Keys s κ m A)
    (hi : Inv m b L A M l) {r : Path} (hr : r ∈ l) : rdP M r s.key = some (ofN s.kt (κ r)) := by
  have hrA : r ∈ A := hi.2.1.mem_iff.mp hr
  have hne := root_ne hA hk hrA
  show readMem M (fldPath r s.key) = _
  rw [hi.2.2.2 _ (fun w hw => by
      rw [hw]; exact overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hne))
    (by rw [show readMem m (fldPath r s.key) = _ from (hk r hrA).1]; rfl)]
  exact (hk r hrA).1

/-- One element written keeps the state, with the list set. -/
theorem inv_set {m M : Mem} {b L : Nat} {l : List Path} (hA : Arr M b L l) (hpw : PWrites (BlkW b) m M)
    {vs : List Value} (hb : M.hp.get? b = some (.arr vs)) {i : Nat} (hl : i < l.length) (q : Path) :
    Arr (wrA M b vs i (.ptr q)) b L (l.set i q) ∧ PWrites (BlkW b) m (wrA M b vs i (.ptr q)) :=
  ⟨arr_set hA hb hl q, ThashC.PWrites.wrA hpw rfl _ _ _⟩

/-! ## One exchange -/

section step
variable {p : Program} {c : Cl}

/-- The scratch locals of the sort. -/
def scr : List Ident := ["_k", "_x", "_y", "_j", "_j1", "_go"]

theorem ne_of_nmem {y : Ident} {L : List Ident} (h : y ∉ L) {x : Ident} (hx : x ∈ L) : y ≠ x :=
  fun e => h (e ▸ hx)

theorem u32_pred {j : Nat} (h : j + 1 < 2 ^ 32) : UInt32.ofNat (j + 1) - 1 = UInt32.ofNat j := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, toNat_ofNat h]; simp)]
  rw [toNat_ofNat h, toNat_ofNat (by omega)]; simp

/-- **One iteration of the inner loop**, at `_j = j + 1`: when the key there
is below the one at `j`, the two are exchanged and `_j`, `_j1` step down;
otherwise `_go` is cleared. -/
theorem ex_siftBody {m M : Mem} {b L : Nat} {A l : List Path} {loc : Env} {j : Nat}
    (hA : Arr m b L A) (hk : Keys s κ m A) (hi : Inv m b L A M l) (hj : j + 1 < l.length) (hL : L ≤ 2 ^ 30)
    (ha : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩)) (hJ : loc.get? "_j" = some (.u32 (UInt32.ofNat (j + 1))))
    (hJ1 : loc.get? "_j1" = some (.u32 (UInt32.ofNat j))) (hx : (loc.get? "_x").isSome)
    (hy : (loc.get? "_y").isSome) (hgo : (loc.get? "_go").isSome) :
    Ex p c (siftBody s) (M.toStore loc) (fun σ o => o = .normal ∧ ∃ M' loc', σ = M'.toStore loc' ∧
      (∀ y, y ∉ scr → loc'.get? y = loc.get? y) ∧ (∀ y ∈ scr, (loc'.get? y).isSome ↔ (loc.get? y).isSome) ∧
      if κ l[j + 1] < κ l[j] then Inv m b L A M' (swapAt l j) ∧ loc'.get? "_go" = loc.get? "_go" ∧
        loc'.get? "_j" = some (.u32 (UInt32.ofNat j)) ∧ loc'.get? "_j1" = some (.u32 (UInt32.ofNat j - 1))
      else M' = M ∧ loc'.get? "_go" = some (.bool false)) := by
  obtain ⟨vs, hbM, hvl, -, hlL, hel⟩ := arr_vs hi.1
  have hj32 : j + 1 < 2 ^ 32 := by omega
  have hxr : l[j + 1] ∈ l := List.getElem_mem _
  have hyr : l[j] ∈ l := List.getElem_mem _
  -- `_x = (*_a)[_j]`
  refine s_var hx (ev_idx ha hJ hbM (by rw [toNat_ofNat hj32]; exact hel _ hj)) ?_
  generalize hl1 : loc.set "_x" (.ptr l[j + 1]) = loc1
  have g1 : ∀ y, y ≠ "_x" → loc1.get? y = loc.get? y := fun y h => by rw [← hl1, Env.get?_set_ne _ h]
  have g1x : loc1.get? "_x" = some (.ptr l[j + 1]) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx; rw [hw]; rfl
  -- `_y = (*_a)[_j1]`
  refine s_var (by rw [g1 _ (by decide)]; exact hy)
    (ev_idx (by rw [g1 _ (by decide)]; exact ha) (by rw [g1 _ (by decide)]; exact hJ1) hbM
      (by rw [toNat_ofNat (by omega)]; exact hel _ (by omega))) ?_
  generalize hl2 : loc1.set "_y" (.ptr l[j]) = loc2
  have g2 : ∀ y, y ≠ "_y" → loc2.get? y = loc1.get? y := fun y h => by rw [← hl2, Env.get?_set_ne _ h]
  have g2y : loc2.get? "_y" = some (.ptr l[j]) := by
    rw [← hl2, Env.get?_set_self, g1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hy; rw [hw]; rfl
  have g2x : loc2.get? "_x" = some (.ptr l[j + 1]) := by rw [g2 _ (by decide)]; exact g1x
  have g2a : loc2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact ha
  have g2J : loc2.get? "_j" = some (.u32 (UInt32.ofNat (j + 1))) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact hJ
  have g2J1 : loc2.get? "_j1" = some (.u32 (UInt32.ofNat j)) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact hJ1
  have hkx := hk _ (hi.2.1.mem_iff.mp hxr)
  have hky := hk _ (hi.2.1.mem_iff.mp hyr)
  have hcmp : evalExpr (M.toStore loc2) (lt (kv s "_x") (kv s "_y")) = .ok (.bool (decide (κ l[j + 1] < κ l[j]))) :=
    ev_bin_ok (by decide) (by decide) (ev_fv g2x (key_M hA hk hi hxr) hkx.2) (ev_fv g2y (key_M hA hk hi hyr) hky.2)
      (u64_lt (lt64 hkx.2) (lt64 hky.2))
  have hsome : ∀ y ∈ scr, (loc2.get? y).isSome ↔ (loc.get? y).isSome := fun y _ => by
    rw [← hl2, ← hl1, Env.isSome_get?_set, Env.isSome_get?_set]
  have hkeep : ∀ y, y ∉ scr → loc2.get? y = loc.get? y := fun y hy' => by
    rw [g2 _ (ne_of_nmem hy' (by simp [scr])), g1 _ (ne_of_nmem hy' (by simp [scr]))]
  refine ex_ifB hcmp (fun hlt => ?_) (fun hlt => ?_)
  · -- exchanged
    have hlt' : κ l[j + 1] < κ l[j] := by simpa using hlt
    have hjv : (UInt32.ofNat j).toNat < vs.length := by rw [toNat_ofNat (by omega)]; omega
    refine ex_cons (x_set_idx g2a g2J1 hbM hjv (ev_var g2x)) ?_
    rw [toNat_ofNat (by omega)]
    obtain ⟨hA1, hpw1⟩ := inv_set hi.1 hi.2.2 hbM (show j < l.length by omega) l[j + 1]
    have hb1 : (wrA M b vs j (.ptr l[j + 1])).hp.get? b = some (.arr (vs.set j (.ptr l[j + 1]))) := by
      rw [← ThashC.readMem_root]; exact BheapC.Bh.readMem_wrA_self (by rw [ThashC.readMem_root]; exact hbM) _ _
    have hjv1 : (UInt32.ofNat (j + 1)).toNat < (vs.set j (.ptr l[j + 1])).length := by
      rw [toNat_ofNat hj32, List.length_set]; omega
    refine ex_cons (x_set_idx g2a g2J hb1 hjv1 (ev_var g2y)) ?_
    rw [toNat_ofNat hj32]
    refine s_var (by rw [g2J]; rfl) (ev_var g2J1) ?_
    refine s_var (by rw [Env.isSome_get?_set, g2J1]; rfl)
      (ev_bin_ok (by decide) (by decide) (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact g2J1))
        (b := u32l 1) rfl rfl) ?_
    refine ex_nil ⟨rfl, _, _, rfl, fun y hy' => ?_, fun y hy' => ?_, ?_⟩
    · rw [Env.get?_set_ne _ (ne_of_nmem hy' (by simp [scr])), Env.get?_set_ne _ (ne_of_nmem hy' (by simp [scr]))]
      exact hkeep y hy'
    · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hsome y hy'
    · rw [if_pos hlt']
      have hset : (l.set j l[j + 1]).length = l.length := List.length_set ..
      obtain ⟨hA2, hpw2⟩ := inv_set hA1 hpw1 hb1 (show j + 1 < (l.set j l[j + 1]).length by
        rw [hset]; exact hj) l[j]
      refine ⟨⟨by rw [swapAt_set l j hj]; exact hA2, (swapAt_perm l j).trans hi.2.1, hpw2⟩, ?_, ?_, ?_⟩
      · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), g2 _ (by decide), g1 _ (by decide)]
      · rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, g2J]; rfl
      · rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), g2J1]; rfl
  · -- in place: stop
    have hlt' : ¬ κ l[j + 1] < κ l[j] := by simpa using hlt
    refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hgo) rfl ?_
    refine ex_nil ⟨rfl, _, _, rfl, fun y hy' => ?_, fun y hy' => ?_, ?_⟩
    · rw [Env.get?_set_ne _ (ne_of_nmem hy' (by simp [scr]))]; exact hkeep y hy'
    · rw [Env.isSome_get?_set]; exact hsome y hy'
    · rw [if_neg hlt']
      refine ⟨rfl, ?_⟩
      rw [Env.get?_set_self, g2 _ (by decide), g1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hgo; rw [hw]; rfl

theorem sift_succ {l : List Path} {j : Nat} (h : j + 1 < l.length) :
    sift κ l (j + 1) = if κ l[j + 1] < κ l[j] then sift κ (swapAt l j) j else l := by
  simp only [sift, List.getElem?_eq_getElem (show j < l.length by omega), List.getElem?_eq_getElem h]

/-- **The inner loop**: element `i` moved down into place (`sift`). -/
theorem ex_outerBody {m M : Mem} {b L : Nat} {A l : List Path} {loc : Env} {i : Nat}
    (hA : Arr m b L A) (hk : Keys s κ m A) (hi : Inv m b L A M l) (hil : i < l.length) (hL : L ≤ 2 ^ 30)
    (ha : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩)) (hI : loc.get? "_i" = some (.u32 (UInt32.ofNat i)))
    (hs : ∀ y ∈ scr, (loc.get? y).isSome) :
    Ex p c (outerBody s) (M.toStore loc) (fun σ o => o = .normal ∧ ∃ M' loc', σ = M'.toStore loc' ∧
      (∀ y, y ∉ scr → loc'.get? y = loc.get? y) ∧ (∀ y ∈ scr, (loc'.get? y).isSome) ∧
      Inv m b L A M' (sift κ l i)) := by
  have hlL := (arr_vs hi.1).choose_spec.2.2.2.1
  have hi32 : i < 2 ^ 32 := by omega
  refine s_var (hs "_j" (by simp [scr])) (ev_var hI) ?_
  refine s_var (by rw [Env.isSome_get?_set]; exact hs "_j1" (by simp [scr]))
    (ev_bin_ok (by decide) (by decide) (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hI)) (b := u32l 1) rfl rfl) ?_
  refine s_var (by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hs "_go" (by simp [scr])) (e := bl true) rfl ?_
  generalize hl0 : ((loc.set "_j" (.u32 (UInt32.ofNat i))).set "_j1" (.u32 (UInt32.ofNat i - 1))).set "_go" (.bool true) = loc0
  have g0 : ∀ y, y ∉ scr → loc0.get? y = loc.get? y := fun y hy => by
    rw [← hl0, Env.get?_set_ne _ (ne_of_nmem hy (by simp [scr])), Env.get?_set_ne _ (ne_of_nmem hy (by simp [scr])),
      Env.get?_set_ne _ (ne_of_nmem hy (by simp [scr]))]
  have gs : ∀ y ∈ scr, (loc0.get? y).isSome := fun y hy => by
    rw [← hl0, Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set]; exact hs y hy
  have gI : loc0.get? "_i" = some (.u32 (UInt32.ofNat i)) := by rw [g0 _ (by simp [scr])]; exact hI
  let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M' l' loc', σ = M'.toStore loc' ∧
    (∀ y, y ∉ scr → loc'.get? y = loc.get? y) ∧ (∀ y ∈ scr, (loc'.get? y).isSome) ∧ Inv m b L A M' l' ∧
    l'.length = l.length ∧
    ((loc'.get? "_go" = some (.bool true) ∧ k ≤ i ∧ loc'.get? "_j" = some (.u32 (UInt32.ofNat (i - k))) ∧
      loc'.get? "_j1" = some (.u32 (UInt32.ofNat (i - k) - 1)) ∧ sift κ l i = sift κ l' (i - k)) ∨
     (loc'.get? "_go" = some (.bool false) ∧ sift κ l i = l'))
  let E : CSubset.Store → Prop := fun σ => ∃ M' loc', σ = M'.toStore loc' ∧
    (∀ y, y ∉ scr → loc'.get? y = loc.get? y) ∧ (∀ y ∈ scr, (loc'.get? y).isSome) ∧ Inv m b L A M' (sift κ l i)
  have hset : ∀ (M' : Mem) (loc' : Env) (k : Nat), (∀ y, y ∉ scr → loc'.get? y = loc.get? y) →
      (∀ y ∈ scr, (loc'.get? y).isSome) →
      (∀ y, y ∉ scr → (loc'.set "_k" (.u32 (UInt32.ofNat k))).get? y = loc.get? y) ∧
      (∀ y ∈ scr, ((loc'.set "_k" (.u32 (UInt32.ofNat k))).get? y).isSome) := fun M' loc' k h1 h2 =>
    ⟨fun y hy => by rw [Env.get?_set_ne _ (ne_of_nmem hy (by simp [scr]))]; exact h1 y hy,
     fun y hy => by rw [Env.isSome_get?_set]; exact h2 y hy⟩
  have i_go : loc0.get? "_go" = some (.bool true) := by
    rw [← hl0, Env.get?_set_self, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs "_go" (by simp [scr])); rw [hw]; rfl
  have i_j : loc0.get? "_j" = some (.u32 (UInt32.ofNat (i - 0))) := by
    rw [← hl0, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs "_j" (by simp [scr])); rw [hw]; rfl
  have i_j1 : loc0.get? "_j1" = some (.u32 (UInt32.ofNat (i - 0) - 1)) := by
    rw [← hl0, Env.get?_set_ne _ (by decide), Env.get?_set_self, Env.get?_set_ne _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs "_j1" (by simp [scr])); rw [hw]; rfl
  refine ex_forW_inv (n := i) (evalIndex_var gI |>.trans (by rw [toNat_ofNat hi32])) I E ?_ ?_
    ⟨M, l, loc0, rfl, g0, gs, hi, rfl, Or.inl ⟨i_go, Nat.zero_le _, i_j, i_j1, by rw [Nat.sub_zero]⟩⟩
    (fun σ' hE => ex_nil ⟨rfl, hE⟩)
  · -- one iteration
    rintro k σ hkl ⟨M', l', loc', rfl, h1, h2, hinv, hlen, hc⟩
    rw [toStore_setLocal]
    obtain ⟨h1', h2'⟩ := hset M' loc' k h1 h2
    rcases hc with ⟨hgo, hki, hJ, hJ1, hsf⟩ | ⟨hgo, hsf⟩
    · right
      refine ⟨ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hgo), ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
      have hj1 : j + 1 < l'.length := by omega
      refine ex_mono (ex_siftBody hA hk hinv hj1 hL
          (by rw [h1' _ (by simp [scr])]; exact ha)
          (by rw [Env.get?_set_ne _ (by decide), hJ, hj])
          (by rw [Env.get?_set_ne _ (by decide), hJ1, hj, u32_pred (by omega)])
          (h2' _ (by simp [scr])) (h2' _ (by simp [scr])) (h2' _ (by simp [scr]))) ?_
      rintro σ₁ o ⟨rfl, M'', loc'', rfl, k1, k2, hif⟩
      refine ⟨rfl, M'', ?_⟩
      have hk1 : ∀ y, y ∉ scr → loc''.get? y = loc.get? y := fun y hy => by rw [k1 y hy]; exact h1' y hy
      have hk2 : ∀ y ∈ scr, (loc''.get? y).isSome := fun y hy => (k2 y hy).mpr (h2' y hy)
      rw [hj, sift_succ hj1] at hsf
      by_cases hlt : κ l'[j + 1] < κ l'[j]
      · rw [if_pos hlt] at hif hsf
        obtain ⟨hinv', hgo', hJ', hJ1'⟩ := hif
        have hik : i - (k + 1) = j := by omega
        refine ⟨swapAt l' j, loc'', rfl, hk1, hk2, hinv', by rw [swapAt_length]; exact hlen, Or.inl ⟨?_, by omega, ?_, ?_, ?_⟩⟩
        · rw [hgo', Env.get?_set_ne _ (by decide)]; exact hgo
        · rw [hJ', hik]
        · rw [hJ1', hik]
        · rw [hsf, hik]
      · rw [if_neg hlt] at hif hsf
        obtain ⟨rfl, hgo'⟩ := hif
        exact ⟨l', loc'', rfl, hk1, hk2, hinv, hlen, Or.inr ⟨hgo', hsf⟩⟩
    · left
      refine ⟨ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hgo), M', _, rfl, h1', h2', ?_⟩
      rw [hsf]; exact hinv
  · -- out of iterations
    rintro σ ⟨M', l', loc', rfl, h1, h2, hinv, -, hc⟩
    rw [toStore_setLocal]
    obtain ⟨h1', h2'⟩ := hset M' loc' i h1 h2
    refine ⟨M', _, rfl, h1', h2', ?_⟩
    rcases hc with ⟨-, -, -, -, hsf⟩ | ⟨-, hsf⟩
    · rw [hsf, Nat.sub_self]; exact hinv
    · rw [hsf]; exact hinv

/-- **The insertion sort**, on the block at `_a` holding `A` (`_n = |A|`):
the block ends holding `sortL κ A`, and nothing else is written. -/
theorem ex_sort {m : Mem} {b L : Nat} {A : List Path} {loc : Env} {ks : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hA : Arr m b L A) (hk : Keys s κ m A) (hL : L ≤ 2 ^ 30)
    (ha : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩)) (hn : loc.get? "_n" = some (.u32 (UInt32.ofNat A.length)))
    (hs : ∀ y ∈ "_i" :: scr, (loc.get? y).isSome)
    (k : ∀ M' loc', (∀ y, y ∉ "_i" :: scr → loc'.get? y = loc.get? y) → (∀ y ∈ "_i" :: scr, (loc'.get? y).isSome) →
      Inv m b L A M' (sortL κ A) → Ex p c ks (M'.toStore loc') Q) :
    Ex p c (sortSS s ++ ks) (m.toStore loc) Q := by
  have hAL := (arr_vs hA).choose_spec.2.2.2.1
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ M' loc', σ = M'.toStore loc' ∧
    (∀ y, y ∉ "_i" :: scr → loc'.get? y = loc.get? y) ∧ (∀ y ∈ "_i" :: scr, (loc'.get? y).isSome) ∧
    Inv m b L A M' (isortN κ A i)
  refine ex_forN_inv (n := A.length) (evalIndex_var hn |>.trans (by rw [toNat_ofNat (by omega)])) J ?_
    ⟨m, loc, rfl, fun _ _ => rfl, hs, hA, List.Perm.refl _, PWrites.refl _ _⟩ ?_
  · rintro i σ hi ⟨M', loc', rfl, h1, h2, hinv⟩
    rw [toStore_setLocal]
    have hil : i < (isortN κ A i).length := by rw [isortN_length]; exact hi
    refine ex_mono (ex_outerBody hA hk hinv hil hL
        (by rw [Env.get?_set_ne _ (by decide), h1 _ (by simp [scr])]; exact ha)
        (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h2 "_i" (by simp)); rw [hw]; rfl)
        (fun y hy => by rw [Env.isSome_get?_set]; exact h2 y (List.mem_cons_of_mem _ hy))) ?_
    rintro σ₁ o ⟨rfl, M'', loc'', rfl, k1, k2, hinv'⟩
    refine ⟨rfl, M'', loc'', rfl, fun y hy => ?_, fun y hy => ?_, hinv'⟩
    · rw [k1 y (fun h => hy (List.mem_cons_of_mem _ h)), Env.get?_set_ne _ (fun e => hy (by simp [e]))]
      exact h1 y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [k1 _ (by simp [scr]), Env.isSome_get?_set]; exact h2 _ (by simp)
      · exact k2 y hy
  · rintro σ ⟨M', loc', rfl, h1, h2, hinv⟩
    rw [toStore_setLocal]
    refine k M' _ (fun y hy => by rw [Env.get?_set_ne _ (fun e => hy (by simp [e]))]; exact h1 y hy)
      (fun y hy => by rw [Env.isSome_get?_set]; exact h2 y hy) hinv

end step

/-! ## The array after a sort -/

open Amcc.Gen.Rbtree (SepOn) in
/-- **The array, after the block alone was written** to hold a permutation
of its rows. -/
theorem rep_mk {t : PtraryC.Pa} {m M : Mem} {o : Path} {A A' : List Path} {mx b : Nat}
    (hn : rdP m o t.nN = some (.u32 (UInt32.ofNat A.length))) (hx : rdP m o t.mX = some (.u32 (UInt32.ofNat mx)))
    (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩)) (hpos : 0 < mx) (hob : o.root ≠ .blk b) (hle : A.length ≤ mx)
    (h30 : mx ≤ 2 ^ 30)
    (hu : t.uniq = true → A.Nodup ∧ (∀ r ∈ A, rdP m r t.inl = some (.bool true)) ∧ SepOn o A)
    (hArr : Arr m b mx A) (hArrM : Arr M b mx A') (hp : A'.Perm A) (hpw : PWrites (BlkW b) m M) :
    t.Rep M o A' := by
  have hrd : ∀ P : Path, P.root ≠ .blk b → (readMem m P).isSome → readMem M P = readMem m P := fun P hP hs =>
    hpw.2 P (fun w hw => by rw [hw]; exact overlaps_of_root_ne (Ne.symm hP)) hs
  have ho : ∀ f, (rdP m o f).isSome → rdP M o f = rdP m o f := fun f hs =>
    hrd (fldPath o f) (by simpa [fldPath] using hob) hs
  refine ⟨mx, by rw [ho _ (by rw [hn]; rfl), hn, hp.length_eq], by rw [ho _ (by rw [hx]; rfl), hx],
    Or.inr ⟨hpos, b, by rw [ho _ (by rw [hE]; rfl), hE], hArrM, hob⟩, by rw [hp.length_eq]; exact hle, h30, fun h => ?_⟩
  obtain ⟨hnd, hfl, hsep⟩ := hu h
  obtain ⟨vs, h1, -, hpv, -⟩ := hArr
  refine ⟨hp.symm.nodup hnd, fun r hr => ?_, fun a c ha hc => hsep a c ?_ ?_⟩
  · have hrA := hp.mem_iff.mp hr
    have hne : r.root ≠ .blk b := fld_not_ptrarr h1 hpv (f := t.inl) (by show (rdP m r t.inl).isSome; rw [hfl r hrA]; rfl)
    rw [show rdP M r t.inl = rdP m r t.inl from hrd _ (by simpa [fldPath] using hne) (by show (rdP m r t.inl).isSome; rw [hfl r hrA]; rfl)]
    exact hfl r hrA
  · rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (hp.mem_iff.mp ha)
  · rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (hp.mem_iff.mp hc)

/-! ## The call specifications -/

variable {p : Program}

/-- The block a `Ptrary` points at, as a write set. -/
theorem blkW_of {t : PtraryC.Pa} {m : Mem} {o : Path} {b : Nat} (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩))
    {w : Path} (hw : BlkW b w) : t.blkW m o w := ⟨b, hE, hw⟩

/-- **`Lt(a, b)`**: whether `a`'s key is below `b`'s. -/
theorem lt_spec (hlk : lookupFun p (s.c.fn "Lt") = .ok (ltDef s)) {m : Mem} {qa qb : Path} {x y : Nat}
    (ha : rdP m qa s.key = some (ofN s.kt x)) (hxa : x < 2 ^ fbits s.kt)
    (hb : rdP m qb s.key = some (ofN s.kt y)) (hyb : y < 2 ^ fbits s.kt) (d : Nat) :
    callAt p d m (s.c.fn "Lt") [.ptr qa, .ptr qb] = .ok (m, some (.bool (decide (x < y)))) :=
  callAt_ret_read hlk rfl rfl (ev_bin_ok (by decide) (by decide) (ev_fv rfl ha hxa) (ev_fv rfl hb hyb)
    (u64_lt (lt64 hxa) (lt64 hyb))) d

/-- **`IntInsertionSort(elems, n)`**, on a block holding `A` (`n = |A|`):
the block ends holding `sortL κ A`; nothing else is written. -/
theorem intInsertionSort_spec (hlk : lookupFun p (s.c.fn "IntInsertionSort") = .ok (intInsertionSortDef s))
    {m : Mem} {b L : Nat} {A : List Path} (hA : Arr m b L A) (hL : L ≤ 2 ^ 30) (hk : Keys s κ m A) (d : Nat) :
    ∃ m', callAt p d m (s.c.fn "IntInsertionSort") [.ptr ⟨.blk b, []⟩, .u32 (UInt32.ofNat A.length)] = .ok (m', none) ∧
      Arr m' b L (sortL κ A) ∧ PWrites (BlkW b) m m' := by
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d) (R := fun m' r => r = none ∧ Arr m' b L (sortL κ A) ∧ PWrites (BlkW b) m m')
    hlk (rfl : buildFrame m (intInsertionSortDef s) [.ptr ⟨.blk b, []⟩, .u32 (UInt32.ofNat A.length)] =
      .ok [("elems", .ptr ⟨.blk b, []⟩), ("n", .u32 (UInt32.ofNat A.length)), ("_n", .u32 0), ("_a", .null),
        ("_i", .u32 0), ("_j", .u32 0), ("_j1", .u32 0), ("_k", .u32 0), ("_go", .bool false), ("_x", .null),
        ("_y", .null)]) rfl (by
      refine s_var rfl (ev_var rfl) ?_
      refine s_var rfl (ev_var rfl) ?_
      refine ex_sort (κ := κ) hA hk hL rfl rfl (fun y hy => by simp [scr] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun M' loc' _ _ hinv => ex_nil ⟨rfl, hinv.1, hinv.2.2⟩))
  obtain ⟨rfl, h3, h4⟩ := h2
  exact ⟨m', h1, h3, h4⟩

/-- **`InsertionSort()`** (and `HeapSort()`, `QuickSort()`: one body): the
array ends holding `sortL κ A` — its rows, sorted by key; only the block is
written. -/
theorem sort_spec {u : Bool} {op : String} (hlk : lookupFun p (s.c.fn op) = .ok (sortDef s op))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt s.c o)
    (hr : ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m o A) (hk : Keys s κ m A) (d : Nat) :
    ∃ m', callAt p d m (s.c.fn op) (argsV s.c o) = .ok (m', none) ∧
      ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m' o (sortL κ A) ∧
      PWrites (({ c := s.c, uniq := u } : PtraryC.Pa).blkW m o) m m' := by
  let t : PtraryC.Pa := { c := s.c, uniq := u }
  have hr' := hr
  obtain ⟨mx, hn, hx, hc, hle, h30, hu⟩ := hr'
  have hfr := frame_fnPV (c := s.c) hown (PtraryC.Pa.rep_glob t hr hown) (op := op) (ps := []) (r := none) (ls := sortLs s)
    (body := [set (lv "_n") (s.c.rpf "n"), set (lv "_a") (s.c.rpf "elems")] ++ sortSS s) rfl
    (by intro ld hld; simp [sortLs, Ptrary.arrL, ptrL, u32L, boolL, LocalDef.zeroed, nul] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩) (vs := []) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOfV s.c o [] [] (sortLs s)).get? "parent" = some (.ptr o) := by frame_get hown
  have hsome : ∀ y ∈ ["_n", "_a"] ++ "_i" :: scr, ((frameOfV s.c o [] [] (sortLs s)).get? y).isSome := by
    intro y hy; simp [scr] at hy
    revert hown; unfold OwnerAt frameOfV
    cases s.c.glob <;> intro hh <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Env.get?, bp, nlv, initV, sortLs, Ptrary.arrL, u32L, boolL, ptrL, LocalDef.zeroed]
  obtain ⟨vE, hvE⟩ : ∃ vE, rdP m o t.eE = some vE := by
    rcases hc with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d)
    (R := fun m' r => r = none ∧ t.Rep m' o (sortL κ A) ∧ PWrites (t.blkW m o) m m') hlk hfr rfl (by
      refine s_var (hsome "_n" (by simp)) (ev_pq hpar hn) ?_
      refine s_var (by rw [Env.isSome_get?_set]; exact hsome "_a" (by simp))
        (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hpar) hvE) ?_
      generalize hl : ((frameOfV s.c o [] [] (sortLs s)).set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" vE = loc
      have gn : loc.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_self]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp)); rw [hw]; rfl
      have ga : loc.get? "_a" = some vE := by
        rw [← hl, Env.get?_set_self, Env.get?_set_ne _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
      have gs : ∀ y ∈ "_i" :: scr, (loc.get? y).isSome := fun y hy => by
        rw [← hl, Env.isSome_get?_set, Env.isSome_get?_set]; exact hsome y (by simp [hy])
      rcases hc with ⟨h0, hnull⟩ | ⟨hpos, b, hE, hArr, hob⟩
      · -- no block: no row
        have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hA0
        refine ex_forN_inv (n := 0) (evalIndex_var gn) (fun _ σ => σ.toMem = m) (fun i _ hi => absurd hi (by omega))
          rfl (fun σ' h => ex_nil ⟨rfl, ?_, ?_⟩)
        · show t.Rep (σ'.setLocal "_i" _).toMem o []
          have : (σ'.setLocal "_i" (.u32 (UInt32.ofNat 0))).toMem = m := h
          rw [this]; exact hr
        · have : (σ'.setLocal "_i" (.u32 (UInt32.ofNat 0))).toMem = m := h
          rw [this]; exact PWrites.refl _ _
      · rw [hE] at hvE; cases hvE
        refine ex_sort (κ := κ) hArr hk h30 ga gn gs (fun M' loc' _ _ hinv => ex_nil ⟨rfl, ?_, ?_⟩)
        · exact rep_mk hn hx hE hpos hob hle h30 hu hArr hinv.1 (sortL_perm κ A) hinv.2.2
        · exact PWrites.mono (fun w hw => blkW_of hE hw) hinv.2.2)
  obtain ⟨rfl, h3, h4⟩ := h2
  exact ⟨m', h1, h3, h4⟩

/-! ## `SortedQ` -/

theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) : (e.set x v).get? x = some v := by
  rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; rw [hw]; rfl

theorem take_concat {A : List Path} {k : Nat} (hk : k < A.length) : A.take (k + 1) = A.take k ++ [A[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem sorted_take_succ {A : List Path} {k : Nat} (hk : k + 1 < A.length) :
    Sorted κ (A.take (k + 2)) ↔ Sorted κ (A.take (k + 1)) ∧ κ A[k] ≤ κ A[k + 1] := by
  rw [take_concat hk, sorted_append]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3 _ (by rw [take_concat (show k < A.length by omega)]; exact List.mem_append_right _ (List.mem_singleton_self _)) _ (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    rw [take_concat (by omega)] at ha h1
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.le_trans ((sorted_append κ).mp h1 |>.2.2 a ha _ (by simp)) h2
    · simp at ha; subst ha; exact h2

theorem sorted_take_one (A : List Path) : Sorted κ (A.take 1) := by
  cases A with
  | nil => exact List.Pairwise.nil
  | cons a l => simp [Sorted]

/-- **`SortedQ()`**: whether the rows are in order of their keys. Nothing is written. -/
theorem sortedQ_spec {u : Bool} (hlk : lookupFun p (s.c.fn "SortedQ") = .ok (sortedQDef s))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt s.c o)
    (hr : ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m o A) (hk : Keys s κ m A) (d : Nat) :
    callAt p d m (s.c.fn "SortedQ") (argsV s.c o) = .ok (m, some (.bool (decide (Sorted κ A)))) := by
  let t : PtraryC.Pa := { c := s.c, uniq := u }
  have hr' := hr
  obtain ⟨mx, hn, hx, hc, hle, h30, hu⟩ := hr'
  let ls : List LocalDef := [u32L "_n", Ptrary.arrL s.c "_a", u32L "_i", u32L "_j", ptrL "_x" s.c.elem,
    ptrL "_y" s.c.elem, boolL "_ok"]
  have hfr := frame_fnPV (c := s.c) hown (PtraryC.Pa.rep_glob t hr hown) (op := "SortedQ") (ps := [])
    (r := some (.scalar .bool)) (ls := ls)
    (body := [ set (lv "_n") (s.c.rpf "n"), set (lv "_a") (s.c.rpf "elems"), set (lv "_ok") (bl true)
      , .forN "_i" (.var "_n") (blk (sortedBody s)), ret (rv "_ok") ]) rfl
    (by intro ld hld; simp [ls, Ptrary.arrL, ptrL, u32L, boolL, LocalDef.zeroed, nul] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩) (vs := []) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOfV s.c o [] [] ls).get? "parent" = some (.ptr o) := by frame_get hown
  have hsome : ∀ y ∈ ["_n", "_a", "_i", "_j", "_x", "_y", "_ok"], ((frameOfV s.c o [] [] ls).get? y).isSome := by
    intro y hy; simp at hy
    revert hown; unfold OwnerAt frameOfV
    cases s.c.glob <;> intro hh <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Env.get?, bp, nlv, initV, ls, Ptrary.arrL, u32L, boolL, ptrL, LocalDef.zeroed]
  obtain ⟨vE, hvE⟩ : ∃ vE, rdP m o t.eE = some vE := by
    rcases hc with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d)
    (R := fun m' r => m' = m ∧ r = some (.bool (decide (Sorted κ A)))) hlk hfr rfl (by
      refine s_var (hsome "_n" (by simp)) (ev_pq hpar hn) ?_
      refine s_var (by rw [Env.isSome_get?_set]; exact hsome "_a" (by simp))
        (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hpar) hvE) ?_
      refine s_var (by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hsome "_ok" (by simp)) (e := bl true) rfl ?_
      generalize hl : (((frameOfV s.c o [] [] ls).set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" vE).set "_ok"
        (.bool true) = loc
      have gn : loc.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_self]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp)); rw [hw]; rfl
      have ga : loc.get? "_a" = some vE := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_self, Env.get?_set_ne _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
      have gok : loc.get? "_ok" = some (.bool true) := by
        rw [← hl, Env.get?_set_self, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ok" (by simp)); rw [hw]; rfl
      have gs : ∀ y ∈ ["_i", "_j", "_x", "_y"], (loc.get? y).isSome := fun y hy => by
        rw [← hl, Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set]; exact hsome y (by simp at hy ⊢; rcases hy with rfl | rfl | rfl | rfl <;> simp)
      let K : Nat → CSubset.Store → Prop := fun k σ => ∃ loc', σ = m.toStore loc' ∧
        loc'.get? "_a" = some vE ∧ loc'.get? "_ok" = some (.bool (decide (Sorted κ (A.take k)))) ∧
        ∀ y ∈ ["_i", "_j", "_x", "_y"], (loc'.get? y).isSome
      refine ex_forN_inv (n := A.length) (evalIndex_var gn |>.trans (by rw [toNat_ofNat (by omega)])) K ?_
        ⟨loc, rfl, ga, by rw [gok]; simp [List.take_zero, Sorted], gs⟩ ?_
      · rintro k σ hkA ⟨loc', rfl, h1, h2, h3⟩
        rw [toStore_setLocal]
        have gi : (loc'.set "_i" (.u32 (UInt32.ofNat k))).get? "_i" = some (.u32 (UInt32.ofNat k)) := by
          rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h3 "_i" (by simp)); rw [hw]; rfl
        have hk32 : k < 2 ^ 32 := by omega
        have hcnd : evalExpr (m.toStore (loc'.set "_i" (.u32 (UInt32.ofNat k)))) (lt (u32l 0) (rv "_i")) =
            .ok (.bool (decide (0 < k))) := by
          refine ev_bin_ok (by decide) (by decide) rfl (ev_var gi) ?_
          simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide]
          rw [UInt32.lt_iff_toNat_lt, toNat_ofNat hk32]; simp
        refine ex_whenB hcnd (fun hk0 => ?_) (fun hk0 => ?_)
        · -- compare with the one before
          have hk0' : 0 < k := by simpa using hk0
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rcases hc with ⟨h0, -⟩ | ⟨hpos, b, hE, hArr, hob⟩
          · omega
          rw [hE] at hvE; cases hvE
          obtain ⟨vs, hbM, -, -, -, hel⟩ := arr_vs hArr
          have gj1 : ((loc'.set "_i" (.u32 (UInt32.ofNat (j + 1)))).set "_j" (.u32 (UInt32.ofNat j))).get? "_j" =
              some (.u32 (UInt32.ofNat j)) := by
            rw [Env.get?_set_self, Env.get?_set_ne _ (by decide)]
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h3 "_j" (by simp)); rw [hw]; rfl
          refine s_var (by rw [Env.isSome_get?_set]; exact h3 "_j" (by simp))
            (ev_bin_ok (by decide) (by decide) (ev_var gi) (b := u32l 1) rfl
              (show evalBin .sub _ _ = .ok (.u32 (UInt32.ofNat j)) by
                simp only [evalBin]; rw [show Nat.toUInt32 1 = 1 from rfl, u32_pred (by omega)])) ?_
          refine s_var (by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact h3 "_x" (by simp))
            (ev_idx (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact h1)
              (by rw [Env.get?_set_ne _ (by decide)]; exact gi) hbM
              (by rw [toNat_ofNat hk32]; exact hel _ hkA)) ?_
          refine s_var (by rw [Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set]; exact h3 "_y" (by simp))
            (ev_idx (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact h1)
              (by rw [Env.get?_set_ne _ (by decide)]; exact gj1) hbM
              (by rw [toNat_ofNat (by omega)]; exact hel _ (by omega))) ?_
          have hkx := hk _ (List.getElem_mem (show j + 1 < A.length from hkA))
          have hky := hk _ (List.getElem_mem (show j < A.length by omega))
          refine ex_whenB (ev_bin_ok (by decide) (by decide)
              (ev_fv (by rw [Env.get?_set_ne _ (by decide), gss (by simp only [Env.isSome_get?_set]; exact h3 "_x" (by simp))])
                hkx.1 hkx.2)
              (ev_fv (gss (by simp only [Env.isSome_get?_set]; exact h3 "_y" (by simp))) hky.1 hky.2)
              (u64_lt (lt64 hkx.2) (lt64 hky.2))) (fun hlt => ?_) (fun hlt => ?_)
          · refine s_var (by simp [Env.isSome_get?_set]; rw [h2]; rfl) (e := bl false) rfl (ex_nil ⟨rfl, _, rfl, ?_, ?_, ?_⟩)
            · simp only [Env.get?_set_ne _ (show "_a" ≠ "_ok" by decide), Env.get?_set_ne _ (show "_a" ≠ "_y" by decide),
                Env.get?_set_ne _ (show "_a" ≠ "_x" by decide), Env.get?_set_ne _ (show "_a" ≠ "_j" by decide),
                Env.get?_set_ne _ (show "_a" ≠ "_i" by decide)]
              exact h1
            · rw [Env.get?_set_self]
              simp only [Env.get?_set_ne _ (show "_ok" ≠ "_y" by decide), Env.get?_set_ne _ (show "_ok" ≠ "_x" by decide),
                Env.get?_set_ne _ (show "_ok" ≠ "_j" by decide), Env.get?_set_ne _ (show "_ok" ≠ "_i" by decide), h2]
              simp only [Option.map_some, Option.some.injEq, Value.bool.injEq]
              have hlt' : κ A[j + 1] < κ A[j] := by simpa using hlt
              symm; rw [decide_eq_false_iff_not, sorted_take_succ hkA]; exact fun h => absurd h.2 (by omega)
            · intro y hy; simp only [Env.isSome_get?_set]; exact h3 y hy
          · refine ex_nil ⟨rfl, _, rfl, ?_, ?_, ?_⟩
            · simp only [Env.get?_set_ne _ (show "_a" ≠ "_y" by decide),
                Env.get?_set_ne _ (show "_a" ≠ "_x" by decide), Env.get?_set_ne _ (show "_a" ≠ "_j" by decide),
                Env.get?_set_ne _ (show "_a" ≠ "_i" by decide)]
              exact h1
            · simp only [Env.get?_set_ne _ (show "_ok" ≠ "_y" by decide), Env.get?_set_ne _ (show "_ok" ≠ "_x" by decide),
                Env.get?_set_ne _ (show "_ok" ≠ "_j" by decide), Env.get?_set_ne _ (show "_ok" ≠ "_i" by decide), h2]
              have hlt' : ¬ κ A[j + 1] < κ A[j] := by simpa using hlt
              congr 2
              by_cases hs : Sorted κ (A.take (j + 1))
              · simp only [hs, decide_true]; symm; rw [decide_eq_true_iff, sorted_take_succ hkA]; exact ⟨hs, by omega⟩
              · simp only [hs, decide_false]; symm; rw [decide_eq_false_iff_not, sorted_take_succ hkA]; exact fun h => hs h.1
            · intro y hy; simp only [Env.isSome_get?_set]; exact h3 y hy
        · have hk0' : k = 0 := by simpa using hk0
          subst hk0'
          refine ex_nil ⟨rfl, _, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact h1, ?_, ?_⟩
          · rw [Env.get?_set_ne _ (by decide), h2]
            rw [decide_eq_true (sorted_take_one A), decide_eq_true (show Sorted κ (A.take 0) by simp [Sorted])]
          · intro y hy; rw [Env.isSome_get?_set]; exact h3 y hy
      · rintro σ ⟨loc', rfl, -, h2, -⟩
        rw [toStore_setLocal]
        refine ex_ret (x_ret_some (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact h2))) ⟨rfl, ?_⟩
        rw [List.take_length]; rfl)
  obtain ⟨rfl, rfl⟩ := h2
  exact h1

/-! ## `Swap`, `Rotleft` -/

/-- Three distinct elements rotated left is two exchanges, so a permutation. -/
theorem rot_perm (A : List Path) {i j k : Nat} (hi : i < A.length) (hj : j < A.length) (hk : k < A.length)
    (_hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (((A.set i A[j]).set j A[k]).set k A[i]).Perm A := by
  let B := (A.set i A[j]).set j A[i]
  have hB : B.length = A.length := by simp [B]
  have hBk : B[k]'(by rw [hB]; exact hk) = A[k] := by
    simp only [B]; rw [List.getElem_set_ne hjk, List.getElem_set_ne hik]
  have hBj : B[j]'(by rw [hB]; exact hj) = A[i] := by simp [B]
  have e : ((A.set i A[j]).set j A[k]).set k A[i] = (B.set j B[k]).set k B[j] := by
    rw [hBk, hBj]; simp only [B, List.set_set]
  rw [e]
  exact (List.set_set_perm (by rw [hB]; exact hj) (by rw [hB]; exact hk)).trans (List.set_set_perm hi hj)

/-- The frame of `Swap`/`Rotleft`. -/
theorem idx_frame {u : Bool} {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt s.c o)
    (hr : ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m o A) {op : String} {ps : List (Ident × ValTy)}
    {vs : List Value} {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true) (hl : ps.length = vs.length) :
    buildFrame m (s.c.fnP op ps none [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem] body) (argsV s.c o ++ vs) =
      .ok (frameOfV s.c o ps vs [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem]) :=
  frame_fnPV (c := s.c) hown (PtraryC.Pa.rep_glob { c := s.c, uniq := u } hr hown) hm
    (by intro ld hld; simp [Ptrary.arrL, ptrL, nul] at hld; rcases hld with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩) hl

/-- **`Swap(i, j)`** (`i`, `j` within the array): elements `i` and `j`
exchanged; only the block is written. -/
theorem swap_spec {u : Bool} (hlk : lookupFun p (s.c.fn "Swap") = .ok (swapDef s))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt s.c o)
    (hr : ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m o A) {i j : Nat} (hi : i < A.length) (hj : j < A.length)
    (d : Nat) :
    ∃ m', callAt p d m (s.c.fn "Swap") (argsV s.c o ++ [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j)]) = .ok (m', none) ∧
      ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m' o ((A.set i A[j]).set j A[i]) ∧
      PWrites (({ c := s.c, uniq := u } : PtraryC.Pa).blkW m o) m m' := by
  let t : PtraryC.Pa := { c := s.c, uniq := u }
  have hr' := hr
  obtain ⟨mx, hn, hx, hc, hle, h30, hu⟩ := hr'
  rcases hc with ⟨h0, -⟩ | ⟨hpos, b, hE, hArr, hob⟩
  · omega
  obtain ⟨vs, hbM, hvl, -, hlA, hel⟩ := arr_vs hArr
  have hfr := idx_frame hown hr (op := "Swap") (ps := [("i", .scalar .u32), ("j", .scalar .u32)])
    (vs := [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j)])
    (body := [ set (lv "_a") (s.c.rpf "elems"), set (lv "_t") (.rd (at_ "_a" "i"))
      , set (at_ "_a" "i") (.rd (at_ "_a" "j")), set (at_ "_a" "j") (rv "_t") ]) rfl rfl
  let F := frameOfV s.c o [("i", .scalar .u32), ("j", .scalar .u32)] [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j)]
    [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem]
  have fp : F.get? "parent" = some (.ptr o) := by simp only [F]; pa_get hown
  have fi : F.get? "i" = some (.u32 (UInt32.ofNat i)) := by simp only [F]; pa_get hown
  have fj : F.get? "j" = some (.u32 (UInt32.ofNat j)) := by simp only [F]; pa_get hown
  have fa : (F.get? "_a").isSome := by simp only [F]; pa_get hown
  have ft : (F.get? "_t").isSome := by simp only [F]; pa_get hown
  have hi32 : i < 2 ^ 32 := by omega
  have hj32 : j < 2 ^ 32 := by omega
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d)
    (R := fun m' r => r = none ∧ t.Rep m' o ((A.set i A[j]).set j A[i]) ∧ PWrites (t.blkW m o) m m') hlk hfr rfl (by
      refine s_var fa (ev_pq fp hE) ?_
      have ga : (F.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := gss fa
      refine s_var (by rw [Env.isSome_get?_set]; exact ft)
        (ev_idx ga (by rw [Env.get?_set_ne _ (by decide)]; exact fi) hbM (by rw [toNat_ofNat hi32]; exact hel i hi)) ?_
      generalize hl : (F.set "_a" (.ptr ⟨.blk b, []⟩)).set "_t" (.ptr A[i]) = loc
      have la : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [← hl, Env.get?_set_ne _ (by decide)]; exact ga
      have li : loc.get? "i" = some (.u32 (UInt32.ofNat i)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact fi
      have lj : loc.get? "j" = some (.u32 (UInt32.ofNat j)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact fj
      have lt' : loc.get? "_t" = some (.ptr A[i]) := by rw [← hl]; exact gss (by rw [Env.isSome_get?_set]; exact ft)
      refine ex_cons (x_set_idx la li hbM (by rw [toNat_ofNat hi32]; omega)
        (ev_idx la lj hbM (by rw [toNat_ofNat hj32]; exact hel j hj))) ?_
      rw [toNat_ofNat hi32]
      obtain ⟨hA1, hpw1⟩ := inv_set hArr (PWrites.refl _ _) hbM hi A[j]
      have hb1 : (wrA m b vs i (.ptr A[j])).hp.get? b = some (.arr (vs.set i (.ptr A[j]))) := by
        rw [← ThashC.readMem_root]; exact BheapC.Bh.readMem_wrA_self (by rw [ThashC.readMem_root]; exact hbM) _ _
      refine ex_cons (x_set_idx la lj hb1 (by rw [toNat_ofNat hj32, List.length_set]; omega) (ev_var lt')) ?_
      rw [toNat_ofNat hj32]
      obtain ⟨hA2, hpw2⟩ := inv_set hA1 hpw1 hb1 (by rw [List.length_set]; exact hj) A[i]
      exact ex_nil ⟨rfl, rep_mk hn hx hE hpos hob hle h30 hu hArr hA2 (List.set_set_perm hi hj) hpw2,
        PWrites.mono (fun w hw => blkW_of hE hw) hpw2⟩)
  obtain ⟨rfl, h3, h4⟩ := h2
  exact ⟨m', h1, h3, h4⟩

/-- **`Rotleft(i, j, k)`** (three distinct elements of the array): elements
`i`, `j`, `k` take the values of `j`, `k`, `i`; only the block is written. -/
theorem rotleft_spec {u : Bool} (hlk : lookupFun p (s.c.fn "Rotleft") = .ok (rotleftDef s))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt s.c o)
    (hr : ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m o A) {i j k : Nat} (hi : i < A.length) (hj : j < A.length)
    (hk : k < A.length) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (d : Nat) :
    ∃ m', callAt p d m (s.c.fn "Rotleft")
        (argsV s.c o ++ [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j), .u32 (UInt32.ofNat k)]) = .ok (m', none) ∧
      ({ c := s.c, uniq := u } : PtraryC.Pa).Rep m' o (((A.set i A[j]).set j A[k]).set k A[i]) ∧
      PWrites (({ c := s.c, uniq := u } : PtraryC.Pa).blkW m o) m m' := by
  let t : PtraryC.Pa := { c := s.c, uniq := u }
  have hr' := hr
  obtain ⟨mx, hn, hx, hc, hle, h30, hu⟩ := hr'
  rcases hc with ⟨h0, -⟩ | ⟨hpos, b, hE, hArr, hob⟩
  · omega
  obtain ⟨vs, hbM, hvl, -, hlA, hel⟩ := arr_vs hArr
  have hfr := idx_frame hown hr (op := "Rotleft") (ps := [("i", .scalar .u32), ("j", .scalar .u32), ("k", .scalar .u32)])
    (vs := [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j), .u32 (UInt32.ofNat k)])
    (body := [ set (lv "_a") (s.c.rpf "elems"), set (lv "_t") (.rd (at_ "_a" "i"))
      , set (at_ "_a" "i") (.rd (at_ "_a" "j")), set (at_ "_a" "j") (.rd (at_ "_a" "k"))
      , set (at_ "_a" "k") (rv "_t") ]) rfl rfl
  let F := frameOfV s.c o [("i", .scalar .u32), ("j", .scalar .u32), ("k", .scalar .u32)]
    [.u32 (UInt32.ofNat i), .u32 (UInt32.ofNat j), .u32 (UInt32.ofNat k)] [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem]
  have fp : F.get? "parent" = some (.ptr o) := by simp only [F]; pa_get hown
  have fi : F.get? "i" = some (.u32 (UInt32.ofNat i)) := by simp only [F]; pa_get hown
  have fj : F.get? "j" = some (.u32 (UInt32.ofNat j)) := by simp only [F]; pa_get hown
  have fk : F.get? "k" = some (.u32 (UInt32.ofNat k)) := by simp only [F]; pa_get hown
  have fa : (F.get? "_a").isSome := by simp only [F]; pa_get hown
  have ft : (F.get? "_t").isSome := by simp only [F]; pa_get hown
  have hi32 : i < 2 ^ 32 := by omega
  have hj32 : j < 2 ^ 32 := by omega
  have hk32 : k < 2 ^ 32 := by omega
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d)
    (R := fun m' r => r = none ∧ t.Rep m' o (((A.set i A[j]).set j A[k]).set k A[i]) ∧ PWrites (t.blkW m o) m m')
    hlk hfr rfl (by
      refine s_var fa (ev_pq fp hE) ?_
      have ga : (F.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := gss fa
      refine s_var (by rw [Env.isSome_get?_set]; exact ft)
        (ev_idx ga (by rw [Env.get?_set_ne _ (by decide)]; exact fi) hbM (by rw [toNat_ofNat hi32]; exact hel i hi)) ?_
      generalize hl : (F.set "_a" (.ptr ⟨.blk b, []⟩)).set "_t" (.ptr A[i]) = loc
      have la : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [← hl, Env.get?_set_ne _ (by decide)]; exact ga
      have li : loc.get? "i" = some (.u32 (UInt32.ofNat i)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact fi
      have lj : loc.get? "j" = some (.u32 (UInt32.ofNat j)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact fj
      have lk : loc.get? "k" = some (.u32 (UInt32.ofNat k)) := by
        rw [← hl, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact fk
      have lt' : loc.get? "_t" = some (.ptr A[i]) := by rw [← hl]; exact gss (by rw [Env.isSome_get?_set]; exact ft)
      refine ex_cons (x_set_idx la li hbM (by rw [toNat_ofNat hi32]; omega)
        (ev_idx la lj hbM (by rw [toNat_ofNat hj32]; exact hel j hj))) ?_
      rw [toNat_ofNat hi32]
      obtain ⟨hA1, hpw1⟩ := inv_set hArr (PWrites.refl _ _) hbM hi A[j]
      have hb1 : (wrA m b vs i (.ptr A[j])).hp.get? b = some (.arr (vs.set i (.ptr A[j]))) := by
        rw [← ThashC.readMem_root]; exact BheapC.Bh.readMem_wrA_self (by rw [ThashC.readMem_root]; exact hbM) _ _
      have hk1 : (vs.set i (.ptr A[j]))[(UInt32.ofNat k).toNat]? = some (.ptr A[k]) := by
        rw [toNat_ofNat hk32, List.getElem?_set_ne hik]; exact hel k hk
      refine ex_cons (x_set_idx la lj hb1 (by rw [toNat_ofNat hj32, List.length_set]; omega) (ev_idx la lk hb1 hk1)) ?_
      rw [toNat_ofNat hj32]
      obtain ⟨hA2, hpw2⟩ := inv_set hA1 hpw1 hb1 (by rw [List.length_set]; exact hj) A[k]
      have hb2 : (wrA (wrA m b vs i (.ptr A[j])) b (vs.set i (.ptr A[j])) j (.ptr A[k])).hp.get? b =
          some (.arr ((vs.set i (.ptr A[j])).set j (.ptr A[k]))) := by
        rw [← ThashC.readMem_root]; exact BheapC.Bh.readMem_wrA_self (by rw [ThashC.readMem_root]; exact hb1) _ _
      refine ex_cons (x_set_idx la lk hb2 (by rw [toNat_ofNat hk32, List.length_set, List.length_set]; omega)
        (ev_var lt')) ?_
      rw [toNat_ofNat hk32]
      obtain ⟨hA3, hpw3⟩ := inv_set hA2 hpw2 hb2 (by rw [List.length_set, List.length_set]; exact hk) A[i]
      exact ex_nil ⟨rfl, rep_mk hn hx hE hpos hob hle h30 hu hArr hA3 (rot_perm A hi hj hk hij hjk hik) hpw3,
        PWrites.mono (fun w hw => blkW_of hE hw) hpw3⟩)
  obtain ⟨rfl, h3, h4⟩ := h2
  exact ⟨m', h1, h3, h4⟩

end Amcc.Gen.Sort
