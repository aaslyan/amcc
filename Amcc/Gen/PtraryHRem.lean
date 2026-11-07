import Amcc.Gen.PtraryH

/-!
# A heap-like `Ptrary`: `Remove`, `RemoveFirst`, `RemoveLast` (card `ptrary-rest`)

`Remove(o, q)`, `q = A[k]`: `q`'s flag cleared, the last row `L` moves into
slot `k` with `idx := k`, the count drops: the rows `hdel A q =
(A.set k L).dropLast` (for `k` the last slot, `A.dropLast`).

* `remove_spec`: `q` a row of the array: the rows `hdel A q`, `q`'s flag
  clear and its `idx` readable; only the count, the block, `q`'s flag and
  the last row's `idx` are written. `remove_out`: flag clear: nothing.
* `removeFirst_spec`, `removeLast_spec`: `NULL` and nothing written for no
  rows; else the first (last) row, removed as `Remove` removes it.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj readMem_blk_wrP readMem_wrA_self rdP_wrP_other rdP_wrA_ne)
open Amcc.Gen.BheapC (args_nil args_lit')
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

/-- **Remove `q` from the rows `A` the heap-like way**: the last row into
`q`'s slot, the last slot dropped. -/
def hdel (A : List Path) (q : Path) : List Path := (A.set (A.idxOf q) (A.getLastD q)).dropLast

theorem idxOf_nodup : ∀ {A : List Path} {k : Nat} (_ : A.Nodup) (hk : k < A.length), A.idxOf A[k] = k
  | a :: A, 0, _, _ => by simp [List.idxOf_cons]
  | a :: A, k + 1, hnd, hk => by
    have hne : a ≠ A[k]'(by simpa using hk) := fun e =>
      (List.nodup_cons.mp hnd).1 (e ▸ List.getElem_mem (by simpa using hk))
    have ih := idxOf_nodup (List.nodup_cons.mp hnd).2 (k := k) (by simpa using hk)
    simp only [List.getElem_cons_succ, List.idxOf_cons, ih]
    rw [show (a == A[k]'(by simpa using hk)) = false by simp [hne]]; rfl

theorem nodup_ne {A : List Path} (hnd : A.Nodup) {i j : Nat} (hi : i < A.length) (hj : j < A.length) (hij : i ≠ j) :
    A[i] ≠ A[j] := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hp i j hi hj h
  · exact fun e => hp j i hj hi h e.symm

/-- The rows after a heap-like remove are rows before. -/
theorem mem_hdel {A : List Path} {q x : Path} (h : x ∈ hdel A q) : x ∈ A := by
  unfold hdel at h
  have h1 := List.dropLast_sublist _ |>.subset h
  rcases List.mem_or_eq_of_mem_set h1 with h2 | rfl
  · exact h2
  · cases A with
    | nil => simp at h
    | cons a A => rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast (by simp)]; exact List.getLast_mem _

/-- `hdel` at `q = A[k]`, by slots. -/
theorem hdel_eq {A : List Path} (hnd : A.Nodup) {k : Nat} (hk : k < A.length) :
    hdel A A[k] = (A.set k A[A.length - 1]).dropLast := by
  unfold hdel
  rw [idxOf_nodup hnd hk, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- A local looked up through the sets a straight-line run made. -/
macro "lget" : tactic => `(tactic| (simp (disch := decide) only [Env.get?_set_ne, Env.get?_set_self, Option.map_some, Option.isSome_some, *]))

namespace Ph

variable (t : Ph)

def remLs : List LocalDef := [u32L "_n", u32L "_i", u32L "_j", Ptrary.arrL t.c "_a", ptrL "_e" t.c.elem]

theorem rem_frame {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) :
    ∃ loc, buildFrame m (PtraryHeap.removeDef t.c) (argsV t.c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧
      loc.get? "_n" = some (.u32 (UInt32.ofNat 0)) ∧ loc.get? "_i" = some (.u32 (UInt32.ofNat 0)) ∧
      loc.get? "_j" = some (.u32 (UInt32.ofNat 0)) ∧ loc.get? "_a" = some .null ∧ loc.get? "_e" = some .null := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.pa.rep_glob hr.1 hown) (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := t.remLs) (body := [when (rf "row" (Ptrary.inF t.c)) (PtraryHeap.removeSS t.c)]) rfl (by
      intro ld hld
      simp only [remLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  refine ⟨_, hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [remLs] <;> pa_get hown

/-- **`Remove(o, q)`, `q` not in (flag clear)**: nothing happens. -/
theorem remove_out {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.pa.inl = some (.bool false)) (d : Nat) :
    callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m, none) := by
  obtain ⟨loc, hfr, hpar, hrow, -⟩ := t.rem_frame (q := q) hown hr
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
    refine ex_when (ev_pq hrow hq) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- **`Remove(o, q)`, `q` a row of the array**: the rows `hdel A q`; `q`'s
flag clear, its `idx` readable; written: the count, the block, `q`'s flag,
the moved row's `idx`. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hq : q ∈ A) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (hdel A q) ∧ rdP m' q t.pa.inl = some (.bool false) ∧ (rdP m' q t.ix).isSome ∧
      PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh) ∧
      rdP m' o t.pa.eE = rdP m o t.pa.eE ∧ rdP m' o t.pa.mX = rdP m o t.pa.mX := by
  obtain ⟨loc, hfr, hpar, hrow, hn, hi, hj, ha, he⟩ := t.rem_frame (q := q) hown hr
  have hpv := Valid.pa t hv
  obtain ⟨⟨mx, hnN, hmX, hcase, hle, hmx30, huq⟩, hix⟩ := hr
  obtain ⟨hnd, hfl, hsep⟩ := huq rfl
  obtain ⟨k, hk, hqd⟩ := List.getElem_of_mem hq
  have hpos : 0 < A.length := by omega
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, hvl, hvp, -, hcs⟩, hob⟩
  · omega
  obtain ⟨n, hnl⟩ : ∃ n, A.length = n := ⟨_, rfl⟩
  have hn1 : n - 1 < A.length := by omega
  generalize hL : A[n - 1] = L
  have hLA : L ∈ A := hL ▸ List.getElem_mem hn1
  have hqA : q ∈ A := hq
  have hrb : ∀ x ∈ A, x.root ≠ .blk b := fun x hx => t.pa.row_root hvs hvp (hfl x hx)
  have hs : ∀ x y, (x = o ∨ x ∈ A) → (y = o ∨ y ∈ A) → Sep x y := hsep
  have hn32 : n < 2 ^ 32 := by omega
  have hiL : t.ix ≠ t.pa.inl := Valid.ix_inl t hv
  have hnI : t.pa.nN ≠ t.pa.inl := (Pa.Valid.inl_par t.pa hpv (by simp [Pa.parFields])).symm
  have hnX : t.pa.nN ≠ t.ix := (Valid.ix_par t hv (by simp [Pa.parFields])).symm
  -- the four writes
  let m1 := wrP m q t.pa.inl (.bool false)
  let m2 := wrP m1 L t.ix (.u32 (UInt32.ofNat k))
  let m3 := wrA m2 b vs k (.ptr L)
  let m4 := wrP m3 o t.pa.nN (.u32 (UInt32.ofNat (n - 1)))
  have rd4 : ∀ x f, Sep q x → Sep L x → Sep o x → x.root ≠ .blk b → (q ≠ x ∨ f ≠ t.pa.inl) →
      (L ≠ x ∨ f ≠ t.ix) → (o ≠ x ∨ f ≠ t.pa.nN) → rdP m4 x f = rdP m x f := by
    intro x f h1 h2 h3 h4 e1 e2 e3
    show rdP (wrP (wrA (wrP (wrP m q t.pa.inl _) L t.ix _) b vs k _) o t.pa.nN _) x f = _
    rw [rdP_wrP_other h3 e3, rdP_wrA_ne h4, rdP_wrP_other h2 e2, rdP_wrP_other h1 e1]
  have hsqo : Sep q o := hs q o (Or.inr hqA) (Or.inl rfl)
  have hsLo : Sep L o := hs L o (Or.inr hLA) (Or.inl rfl)
  have hsqL : Sep q L := hs q L (Or.inr hqA) (Or.inr hLA)
  have hEi : t.pa.eE ≠ t.pa.inl := fun e => Pa.Valid.inl_par t.pa hpv (g := t.pa.eE) (by simp [Pa.parFields]) e.symm
  have hXi : t.pa.mX ≠ t.pa.inl := fun e => Pa.Valid.inl_par t.pa hpv (g := t.pa.mX) (by simp [Pa.parFields]) e.symm
  have hEx : t.pa.eE ≠ t.ix := fun e => Valid.ix_par t hv (g := t.pa.eE) (by simp [Pa.parFields]) e.symm
  have hXx : t.pa.mX ≠ t.ix := fun e => Valid.ix_par t hv (g := t.pa.mX) (by simp [Pa.parFields]) e.symm
  obtain ⟨hEn, -, hnX'⟩ := Pa.Valid.par t.pa hpv
  have hE4 : rdP m4 o t.pa.eE = rdP m o t.pa.eE :=
    rd4 o _ hsqo hsLo (Sep.refl _) hob (Or.inr hEi) (Or.inr hEx) (Or.inr hEn)
  have hX4 : rdP m4 o t.pa.mX = rdP m o t.pa.mX :=
    rd4 o _ hsqo hsLo (Sep.refl _) hob (Or.inr hXi) (Or.inr hXx) (Or.inr (Ne.symm hnX'))
  -- the reads the run makes
  have hfq : rdP m q t.pa.inl = some (.bool true) := hfl q hqA
  have h1n : rdP m1 o t.pa.nN = some (.u32 (UInt32.ofNat n)) := by
    rw [rdP_wrP_other hsqo (Or.inr hnI), hnN, hnl]
  have h1E : rdP m1 o t.pa.eE = some (.ptr ⟨.blk b, []⟩) := by rw [rdP_wrP_other hsqo (Or.inr hEi)]; exact hE
  have h1q : rdP m1 q t.ix = some (.u32 (UInt32.ofNat k)) := by
    rw [rdP_wrP_other (Sep.refl q) (Or.inr hiL), ← hqd]; exact hix k hk
  have h1b : readMem m1 ⟨.blk b, []⟩ = some (.arr vs) := by rw [readMem_blk_wrP (hrb q hqA)]; exact hvs
  have h1L : rdP m1 L t.ix = some (.u32 (UInt32.ofNat (n - 1))) := by
    rw [rdP_wrP_other hsqL (Or.inr hiL), ← hL]; exact hix (n - 1) hn1
  have h2b : readMem m2 ⟨.blk b, []⟩ = some (.arr vs) := by rw [readMem_blk_wrP (hrb L hLA)]; exact h1b
  have h3n : rdP m3 o t.pa.nN = some (.u32 (UInt32.ofNat n)) := by
    show rdP (wrA m2 b vs k _) o _ = _
    rw [rdP_wrA_ne hob, rdP_wrP_other hsLo (Or.inr hnX)]; exact h1n
  have hvL : vs[n - 1]? = some (.ptr L) := by rw [← hL]; exact hcs (n - 1) hn1
  have hkv : k < vs.length := by omega
  have hsub : ∀ loc' : Env, loc'.get? "_n" = some (.u32 (UInt32.ofNat n)) →
      evalExpr (m1.toStore loc') (sub (rv "_n") (u32l 1)) = .ok (.u32 (UInt32.ofNat (n - 1))) := by
    intro loc' hl'
    refine ev_bin_ok (by decide) (by decide) (ev_var hl') rfl ?_
    show Except.ok (Value.u32 (UInt32.ofNat n - (1 : Nat).toUInt32)) = _
    congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le, toNat_ofNat (by omega), toNat_ofNat (by omega)]
    · simp; omega
    · rw [UInt32.le_iff_toNat_le, toNat_ofNat (by omega)]; simp; omega
  -- the rows after
  generalize hA' : (A.set k L).dropLast = A'
  have hA'l : A'.length = n - 1 := by rw [← hA']; simp [hnl]
  have hA'i : ∀ i (h : i < A'.length), A'[i] = if k = i then L else A[i]'(by omega) := by
    intro i h; subst hA'; rw [List.getElem_dropLast, List.getElem_set]
  have hA'mem : ∀ x ∈ A', x ∈ A ∧ x ≠ q := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    rw [hA'i i hi']
    by_cases hki : k = i
    · rw [if_pos hki]
      exact ⟨hLA, fun e => nodup_ne hnd hn1 hk (by omega) (by rw [hL, hqd]; exact e)⟩
    · rw [if_neg hki]
      exact ⟨List.getElem_mem _, fun e => nodup_ne (i := i) hnd (by omega) hk (Ne.symm hki) (by rw [hqd]; exact e)⟩
  have hdel' : hdel A q = A' := by rw [← hA', ← hqd, ← hL, hdel_eq hnd hk]; simp only [hnl]
  rw [hdel']
  have hpost : t.Rep m4 o A' ∧ rdP m4 q t.pa.inl = some (.bool false) ∧ (rdP m4 q t.ix).isSome ∧
      PWrites (t.opW m o (· ∈ A)) m m4 ∧ (m.Fresh → m4.Fresh) ∧
      rdP m4 o t.pa.eE = rdP m o t.pa.eE ∧ rdP m4 o t.pa.mX = rdP m o t.pa.mX := by
    have hx4 : ∀ x ∈ A', ∀ f, (L ≠ x ∨ f ≠ t.ix) → (f ≠ t.pa.nN) → rdP m4 x f = rdP m x f := by
      intro x hx f e2 e3
      obtain ⟨hxA, hxq⟩ := hA'mem x hx
      exact rd4 x f (hs q x (Or.inr hqA) (Or.inr hxA)) (hs L x (Or.inr hLA) (Or.inr hxA))
        (hs o x (Or.inl rfl) (Or.inr hxA)) (hrb x hxA) (Or.inl (Ne.symm hxq)) e2 (Or.inr e3)
    refine ⟨⟨⟨mx, ?_, by rw [hX4]; exact hmX, Or.inr ⟨by omega, b, by rw [hE4]; exact hE, ?_, hob⟩, by omega, hmx30,
      fun _ => ⟨?_, fun x hx => ?_, ?_⟩⟩, fun i hi' => ?_⟩, ?_, ?_, ?_, ?_, hE4, hX4⟩
    · rw [hA'l]; exact rdP_wrP_self (by rw [h3n]; rfl) _
    · refine ⟨vs.set k (.ptr L), ?_, by simp [hvl], fun v hv' => ?_, by omega, fun i hi' => ?_⟩
      · show readMem (wrP m3 o t.pa.nN _) _ = _
        rw [readMem_blk_wrP hob]; exact readMem_wrA_self h2b _ _
      · rcases List.mem_or_eq_of_mem_set hv' with h | rfl
        · exact hvp v h
        · trivial
      · rw [hA'i i hi']
        by_cases hki : k = i
        · rw [if_pos hki, ← hki]; exact List.getElem?_set_self (by omega)
        · rw [if_neg hki, List.getElem?_set_ne hki]; exact hcs i (by omega)
    · refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun i j hi' hj' hij => ?_)
      rw [hA'i i hi', hA'i j hj']
      by_cases hki : k = i
      · rw [if_pos hki, if_neg (show ¬ k = j by omega)]
        exact fun e => nodup_ne (j := j) hnd hn1 (by omega) (by omega) (by rw [hL]; exact e)
      · by_cases hkj : k = j
        · rw [if_neg hki, if_pos hkj]
          exact fun e => nodup_ne (i := i) hnd (by omega) hn1 (by omega) (by rw [hL]; exact e)
        · rw [if_neg hki, if_neg hkj]
          exact nodup_ne hnd _ _ (by omega)
    · rw [hx4 x hx _ (Or.inr (Ne.symm hiL)) (Ne.symm hnI)]; exact hfl x (hA'mem x hx).1
    · intro a c ha hc
      exact hs a c (ha.imp_right (fun h => (hA'mem a h).1)) (hc.imp_right (fun h => (hA'mem c h).1))
    · rw [hA'i i hi']
      by_cases hki : k = i
      · rw [if_pos hki, ← hki]
        show rdP (wrP (wrA (wrP m1 L t.ix _) b vs k _) o t.pa.nN _) L t.ix = _
        rw [rdP_wrP_other hsLo.symm (Or.inr (Ne.symm hnX)), rdP_wrA_ne (hrb L hLA)]
        exact rdP_wrP_self (by rw [h1L]; rfl) _
      · rw [if_neg hki]
        have hiA : A[i]'(by omega) ∈ A' := by
          have := List.getElem_mem (l := A') hi'
          rw [hA'i i hi', if_neg hki] at this; exact this
        rw [hx4 _ hiA _ (Or.inl (fun e => nodup_ne hnd hn1 (show i < A.length by omega) (by omega)
          (by rw [hL]; exact e))) (Ne.symm hnX)]
        exact hix i (by omega)
    · show rdP (wrP (wrA (wrP m1 L t.ix _) b vs k _) o t.pa.nN _) q t.pa.inl = _
      rw [rdP_wrP_other hsqo.symm (Or.inr (Ne.symm hnI)), rdP_wrA_ne (hrb q hqA),
        rdP_wrP_other hsqL.symm (Or.inr (Ne.symm hiL))]
      exact rdP_wrP_self (by rw [hfq]; rfl) _
    · show (rdP (wrP (wrA (wrP m1 L t.ix _) b vs k _) o t.pa.nN _) q t.ix).isSome
      rw [rdP_wrP_other hsqo.symm (Or.inr (Ne.symm hnX)), rdP_wrA_ne (hrb q hqA)]
      by_cases hqL : L = q
      · rw [hqL, rdP_wrP_self (by rw [h1q]; rfl)]; rfl
      · rw [rdP_wrP_other hsqL.symm (Or.inl hqL), h1q]; rfl
    · have W1 : PWrites (t.opW m o (· ∈ A)) m m1 := (PWrites.refl _ m).wrP (Or.inl (Or.inr (Or.inl ⟨q, hqA, rfl⟩))) _
      have W2 : PWrites (t.opW m o (· ∈ A)) m m2 := W1.wrP (Or.inr ⟨L, hLA, rfl⟩) _
      have W3 : PWrites (t.opW m o (· ∈ A)) m m3 :=
        ThashC.PWrites.wrA W2 (Or.inl (Or.inr (Or.inr ⟨b, hE, rfl⟩))) vs k (.ptr L)
      exact W3.wrP (Or.inl (Or.inl ⟨t.pa.nN, by simp [Pa.parFields], rfl⟩)) _
    · intro hf
      exact ThashC.wrP_fresh (ThashC.wrA_fresh (ThashC.wrP_fresh (ThashC.wrP_fresh hf _ _ _) _ _ _)
        (by rw [← ThashC.readMem_root, h2b]; rfl) _ _ _) _ _ _
  -- the run
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o A' ∧ rdP M q t.pa.inl = some (.bool false) ∧
      (rdP M q t.ix).isSome ∧ PWrites (t.opW m o (· ∈ A)) m M ∧ (m.Fresh → M.Fresh) ∧
      rdP M o t.pa.eE = rdP m o t.pa.eE ∧ rdP M o t.pa.mX = rdP m o t.pa.mX) hlk hfr rfl (by
    refine ex_when (ev_pq hrow hfq) ?_
    simp only [if_true, List.append_nil, PtraryHeap.removeSS]
    refine ex_cons (x_set_pq hrow hfq rfl) ?_
    refine s_var (by rw [hn]; rfl) (ev_pq hpar h1n) ?_
    refine s_var (by lget) (ev_pq (by lget) h1E) ?_
    refine s_var (by lget) (hsub _ (by lget)) ?_
    refine s_var (by lget) (ev_pq (by lget) h1q) ?_
    refine s_var (by lget) (ev_idx (b := b) (k := UInt32.ofNat (n - 1)) (by lget) (by lget) (by rw [← ThashC.readMem_root]; exact h1b)
      (by rw [toNat_ofNat (by omega)]; exact hvL)) ?_
    refine ex_cons (x_set_pq (q := L) (by lget) h1L (ev_var (v := .u32 (UInt32.ofNat k)) (by lget))) ?_
    refine ex_cons (x_set_idx (b := b) (k := UInt32.ofNat k) (by lget) (by lget)
      (by rw [← ThashC.readMem_root]; exact h2b) (by rw [toNat_ofNat (by omega)]; exact hkv)
      (ev_var (v := .ptr L) (by lget))) ?_
    rw [toNat_ofNat (show k < 2 ^ 32 by omega)]
    refine ex_cons (x_set_pq (q := o) (by lget) h3n (ev_var (v := .u32 (UInt32.ofNat (n - 1))) (by lget))) ?_
    exact ex_nil ⟨rfl, by simp only [Mem.toStore_toMem]; exact hpost⟩)
  exact ⟨m', hc, hP⟩

/-! ## `RemoveFirst`, `RemoveLast` -/

/-- Their frame: under the root the body names no `parent`, so it has none. -/
theorem re_frame (name op : String) {m : Mem} {o : Path} :
    ∃ loc0, buildFrame m (PtraryHeap.removeEndDef t.c name op) (argsV t.c o) = .ok loc0 ∧
      (t.c.glob = none → loc0.get? "parent" = some (.ptr o)) ∧ loc0.get? "_r" = some .null := by
  unfold argsV
  cases hc : t.c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("_r", .null)], ?_, fun _ => rfl, rfl⟩
    simp [buildFrame, PtraryHeap.removeEndDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, ptrL,
      nul, FieldCtx.eT, ptrT]
    rfl
  | some g =>
    refine ⟨[("_r", .null)], ?_, (fun h => by cases h), rfl⟩
    simp [buildFrame, PtraryHeap.removeEndDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, ptrL,
      nul, FieldCtx.args, blk, Stmt.block, Stmt.when, when, stmtMentions, exprMentions, lvalMentions, call, callTo, ret,
      notNull, ne, rv]
    rfl

/-- **`RemoveFirst`/`RemoveLast`, by the row `op` names**: `NULL` and
nothing written when it names none; else that row, removed as `Remove`
removes it. -/
theorem removeEnd_spec (hv : t.Valid) {p : Program} {name op : String}
    (hlk : lookupFun p (t.c.fn name) = .ok (PtraryHeap.removeEndDef t.c name op))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) {x : Option Path} (d : Nat)
    (hop : callAt p d m (t.c.fn op) (argsV t.c o) = .ok (m, some (encPtr x))) (hx : ∀ q, x = some q → q ∈ A) :
    ∃ m' w, callAt p (d + 1) m (t.c.fn name) (argsV t.c o) = .ok (m', some w) ∧
      ((x = none ∧ w = .null ∧ m' = m) ∨
       (∃ q, x = some q ∧ w = .ptr q ∧ t.Rep m' o (hdel A q) ∧ rdP m' q t.pa.inl = some (.bool false) ∧
          (rdP m' q t.ix).isSome ∧ PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh))) := by
  obtain ⟨loc0, hfr, hpar, hr0⟩ := t.re_frame name op (m := m) (o := o)
  cases x with
  | none =>
    obtain ⟨m', v, hc, hv0, hm'⟩ := callAt_some (P := fun m' v => v = .null ∧ m' = m) hlk hfr rfl (by
      refine ex_call_to (by rw [hr0]; rfl) (args_nil hpar) hop ?_
      have h1 : (loc0.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hr0]; rfl
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h1) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, rfl⟩)
    exact ⟨m', .null, by rw [hv0] at hc; exact hc, Or.inl ⟨rfl, rfl, hm'⟩⟩
  | some q =>
    obtain ⟨m1, hcR, hP⟩ := t.remove_spec hv hlkR hown hr (hx q rfl) d
    obtain ⟨hr1, hfl, hix, hpw, hf, -⟩ := hP
    obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some (P := fun m' v => v = .ptr q ∧ (t.Rep m' o (hdel A q) ∧
        rdP m' q t.pa.inl = some (.bool false) ∧ (rdP m' q t.ix).isSome ∧
        PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh))) hlk hfr rfl (by
      refine ex_call_to (by rw [hr0]; rfl) (args_nil hpar) hop ?_
      have h1 : (loc0.set "_r" (.ptr q)).get? "_r" = some (.ptr q) := by rw [Env.get?_set_self, hr0]; rfl
      have hp1 : t.c.glob = none → (loc0.set "_r" (.ptr q)).get? "parent" = some (.ptr o) := fun h => by
        rw [Env.get?_set_ne _ (by decide)]; exact hpar h
      refine ex_when (β := true) (ev_bin_ok (by decide) (by decide) (ev_var h1) rfl rfl) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_call (args_lit' hp1 (rv "_r") (ev_var h1)) hcR ?_
      exact ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, hr1, hfl, hix, hpw, hf⟩)
    exact ⟨m', .ptr q, hc, Or.inr ⟨q, rfl, rfl, hP⟩⟩

/-- **`RemoveFirst()`**: `NULL` for no rows, nothing written; else the first
row, removed (the last row moves into its slot). -/
theorem removeFirst_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveFirst") = .ok (PtraryHeap.removeFirstDef t.c))
    (hlkF : lookupFun p (t.c.fn "First") = .ok (PtraryHeap.firstDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    ∃ m' w, callAt p (d + 1) m (t.c.fn "RemoveFirst") (argsV t.c o) = .ok (m', some w) ∧
      ((A = [] ∧ w = .null ∧ m' = m) ∨
       (∃ q, A.head? = some q ∧ w = .ptr q ∧ t.Rep m' o (hdel A q) ∧ rdP m' q t.pa.inl = some (.bool false) ∧
          (rdP m' q t.ix).isSome ∧ PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh))) := by
  obtain ⟨m', w, hc, h⟩ := t.removeEnd_spec hv hlk hlkR hown hr d (t.first_spec hlkF hown hr d)
    (fun q hq => List.mem_of_head? hq)
  exact ⟨m', w, hc, h.imp_left (fun ⟨h1, h2⟩ => ⟨List.head?_eq_none_iff.mp h1, h2⟩)⟩

/-- **`RemoveLast()`**: `NULL` for no rows, nothing written; else the last
row, removed (`hdel A q` is then `A.dropLast`). -/
theorem removeLast_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveLast") = .ok (PtraryHeap.removeLastDef t.c))
    (hlkL : lookupFun p (t.c.fn "Last") = .ok (PtraryHeap.lastDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    ∃ m' w, callAt p (d + 1) m (t.c.fn "RemoveLast") (argsV t.c o) = .ok (m', some w) ∧
      ((A = [] ∧ w = .null ∧ m' = m) ∨
       (∃ q, A.getLast? = some q ∧ w = .ptr q ∧ t.Rep m' o (hdel A q) ∧ rdP m' q t.pa.inl = some (.bool false) ∧
          (rdP m' q t.ix).isSome ∧ PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh))) := by
  obtain ⟨m', w, hc, h⟩ := t.removeEnd_spec hv hlk hlkR hown hr d (t.last_spec hlkL hown hr d)
    (fun q hq => List.mem_of_getLast? hq)
  exact ⟨m', w, hc, h.imp_left (fun ⟨h1, h2⟩ => ⟨List.getLast?_eq_none_iff.mp h1, h2⟩)⟩

/-- Removing the last row the heap-like way drops it. -/
theorem hdel_last {A : List Path} (hnd : A.Nodup) {q : Path} (hq : A.getLast? = some q) : hdel A q = A.dropLast := by
  have hne : A ≠ [] := fun h => by rw [h] at hq; cases hq
  have hpos : 0 < A.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hq
  cases hq
  rw [hdel_eq hnd (by omega), List.set_getElem_self]

end Ph

end Amcc.Gen.PtraryC
