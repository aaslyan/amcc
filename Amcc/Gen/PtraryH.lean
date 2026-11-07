import Amcc.Gen.PtraryHeap
import Amcc.Gen.PtraryProof

/-!
# A heap-like `Ptrary` in memory, and its readers (card `ptrary-rest`)

* `Ph.Rep m o A`: `unique:Y`'s representation (`Pa.Rep` of `t.pa`), and
  every row's `idx` is its position.
* `Ph.opW`: `Pa.opW` and the rows' `idx`.
* `rep_pa`: the readers (`Find`, `qFind`, `qLast`, `N`, `EmptyQ`, `InAryQ`)
  are `unique:Y`'s, and their specifications hold through it.
* `reserve_spec`: `Pa.reserve_spec`, which writes no `idx`.
* `first_spec`, `last_spec`: `A.head?`, `A.getLast?`.
* `removeAll_spec`: `Pa.removeAll_spec`; no rows.
* `rep_zero`, `rep_frame`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

namespace Ph

variable (t : Ph)

/-- The `unique:Y` array it is. -/
abbrev pa : Pa := { c := t.c, uniq := true }

abbrev ix : Ident := PtraryHeap.idxF t.c

/-- **A usable field**: its names are distinct. -/
def Valid : Prop := (t.ix :: t.pa.inl :: t.pa.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

theorem Valid.pa (hv : t.Valid) : t.pa.Valid := (List.nodup_cons.mp hv).2

theorem Valid.ix_inl (hv : t.Valid) : t.ix ≠ t.pa.inl := by
  intro e; unfold Valid at hv; rw [e] at hv; simp at hv

theorem Valid.ix_par (hv : t.Valid) {g : Ident} (hg : g ∈ t.pa.parFields) : t.ix ≠ g := by
  intro e; subst e; unfold Valid at hv; exact (List.nodup_cons.mp hv).1 (List.mem_cons_of_mem _ hg)

/-- **Memory `m` holds the rows `A`, in order, at owner `o`**, each row's
`idx` its position. -/
def Rep (m : Mem) (o : Path) (A : List Path) : Prop :=
  t.pa.Rep m o A ∧ ∀ i (h : i < A.length), rdP m A[i] t.ix = some (.u32 (UInt32.ofNat i))

/-- **What an operation writes**: `Pa.opW`, and the `idx` of the rows `R`. -/
def opW (m : Mem) (o : Path) (R : Path → Prop) (w : Path) : Prop :=
  t.pa.opW m o R w ∨ ∃ x, R x ∧ w = fldPath x t.ix

theorem rep_pa {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) : t.pa.Rep m o A := hr.1

theorem opW_of_pa {m : Mem} {o : Path} {R : Path → Prop} {w : Path} (h : t.pa.opW m o R w) : t.opW m o R w := Or.inl h

/-- No rows: `unique:Y`'s, with nothing more to say. -/
theorem rep_nil {m : Mem} {o : Path} (h : t.pa.Rep m o []) : t.Rep m o [] := ⟨h, fun _ h => by simp at h⟩

/-- A row of the array is not in a block of pointers, and is separate from the owner. -/
theorem rep_row {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) {x : Path} (hx : x ∈ A) :
    Sep o x ∧ ∀ b, rdP m o t.pa.eE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b := by
  obtain ⟨mx, -, -, hc, -, -, huq⟩ := hr.1
  obtain ⟨-, hfl, hsep⟩ := huq rfl
  refine ⟨hsep o x (Or.inl rfl) (Or.inr hx), fun b hb => ?_⟩
  rcases hc with ⟨-, h⟩ | ⟨-, b', hb', ⟨vs, hvs, -, hvp, -⟩, -⟩
  · rw [h] at hb; cases hb
  · rw [hb'] at hb; cases hb
    exact t.pa.row_root hvs hvp (hfl x hx)

/-- **A row's `idx` through a `Pa` operation**, which writes no `idx`. -/
theorem ix_keep (hv : t.Valid) {m m' : Mem} {o : Path} {R : Path → Prop} {x : Path}
    (hw : PWrites (t.pa.opW m o R) m m') (hso : Sep o x) (hR : ∀ y, R y → Sep y x)
    (hroot : ∀ b, rdP m o t.pa.eE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b) {w : Value}
    (hx : rdP m x t.ix = some w) : rdP m' x t.ix = some w := by
  rw [keep_fld hw (by rw [hx]; rfl) (fun w' h => ?_)]; exact hx
  rcases h with ⟨g, hg, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨b, hbE, rfl⟩
  · exact fld_nov hso (fun _ => (Valid.ix_par t hv hg).symm)
  · exact fld_nov (hR y hy) (fun _ => (Valid.ix_inl t hv).symm)
  · exact root_nov (hroot b hbE)

/-- `Pa.Rep` through a write of a row's `idx`, the row separate from the owner and the rows, outside the block. -/
theorem pa_wrIx (hv : t.Valid) {M : Mem} {o q : Path} {A : List Path} (hr : t.pa.Rep M o A)
    (hsep : SepOn o (q :: A)) (hqb : ∀ b, rdP M o t.pa.eE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b) (w : Value) :
    t.pa.Rep (wrP M q t.ix w) o A := by
  refine t.pa.rep_frame hr (fun r hrf => readMem_wrP_of ?_)
  rcases hrf with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩
  · exact fld_nov (hsep q o (Or.inr (List.mem_cons_self ..)) (Or.inl rfl)) (fun _ => Valid.ix_par t hv hf)
  · exact fld_nov (hsep q x (Or.inr (List.mem_cons_self ..)) (Or.inr (List.mem_cons_of_mem _ hx)))
      (fun _ => Valid.ix_inl t hv)
  · rw [overlaps_symm]; exact root_nov (hqb b hb)

/-! ## `Reserve`, `RemoveAll` -/

/-- **`Reserve(o, r)`**: `Pa.reserve_spec`, with `Ph.Rep`. -/
theorem reserve_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hfresh : m.Fresh) (r : Nat)
    (hrb : A.length + r ≤ 2 ^ 29) (d : Nat) :
    (∃ k nb, callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb⟩ = false ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → mx0.toNat < A.length + r) ∨
    ∃ m', callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .ok (m', none) ∧ t.Rep m' o A ∧
      (∃ mx, rdP m' o t.pa.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → A.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (fun _ => False)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.pa.eE = some (.ptr ⟨.blk b', []⟩) → t.pa.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → A.length + r ≤ mx0.toNat → m' = m := by
  rcases t.pa.reserve_spec (Valid.pa t hv) hlk hown hr.1 hfresh r hrb d with h | ⟨m', hc, hr', h1, hpw, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨m', hc, ⟨hr', fun i hi => ?_⟩, h1, hpw.mono (fun _ h => Or.inl h), h2, h3, h4⟩
    obtain ⟨hso, hroot⟩ := t.rep_row hr (List.getElem_mem hi)
    exact t.ix_keep hv hpw hso (fun _ h => h.elim) hroot (hr.2 i hi)

/-- **`RemoveAll()`**: no rows; every row's flag clear (`Pa.removeAll_spec`). -/
theorem removeAll_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveAll") = .ok (Ptrary.removeAllDef t.c true))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "RemoveAll") (argsV t.c o) = .ok (m', none) ∧ t.Rep m' o [] ∧
      (∀ q ∈ A, rdP m' q t.pa.inl = some (.bool false)) ∧
      PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh) := by
  obtain ⟨m', hc, hr', hfl, hpw, hf⟩ := t.pa.removeAll_spec (Valid.pa t hv) hlk hown hr.1 d
  exact ⟨m', hc, t.rep_nil hr', hfl rfl, hpw.mono (fun _ h => Or.inl h), hf⟩

/-! ## `First`, `Last` -/

/-- **`First()`**: the first row, `NULL` when there is none; nothing is written. -/
theorem first_spec {p : Program} (hlk : lookupFun p (t.c.fn "First") = .ok (PtraryHeap.firstDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    callAt p d m (t.c.fn "First") (argsV t.c o) = .ok (m, some (encPtr A.head?)) := by
  have hr1 := hr.1
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.pa.rep_glob hr1 hown) (op := "First") (ps := [])
    (r := some t.c.eT) (ls := [u32L "_i", Ptrary.arrL t.c "_a"])
    (body := [ when (eq (t.c.rpf "n") (u32l 0)) [ret t.c.enul]
             , set (lv "_a") (t.c.rpf "elems"), ret (.rd (Ptrary.at_ "_a" "_i")) ]) rfl
    (by simp [u32L, Ptrary.arrL, LocalDef.zeroed, ConstInit]) (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_i", Ptrary.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have h_i : loc.get? "_i" = some (.u32 (UInt32.ofNat 0)) := by rw [← hloc]; pa_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hl := t.pa.rep_len hr1
  have hzero : evalExpr (m.toStore loc) (eq (t.c.rpf "n") (u32l 0)) =
      .ok (.bool (UInt32.ofNat A.length == UInt32.ofNat 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.pa.rep_n hr1)) rfl rfl
  obtain ⟨m', v, hc, hv, rfl⟩ := callAt_some (P := fun m' v => v = encPtr A.head? ∧ m' = m) hlk hfr rfl (by
    refine ex_when hzero ?_
    cases A with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, if_true, List.cons_append, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩
    | cons x A' =>
      have hne : (UInt32.ofNat (x :: A').length == UInt32.ofNat 0) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        exact absurd (ofNat_inj (by simp at hl ⊢; omega) (by decide) e) (by simp)
      rw [hne]
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_mono (t.pa.ex_at hr1 hpar h_a (k := 0) (by simp) h_i) ?_
      rintro σ o' ⟨h1, h2⟩
      exact ⟨_, h1, rfl, h2⟩)
  rw [hv] at hc; exact hc

/-- **`Last()`**: the last row, `NULL` when there is none; nothing is written. -/
theorem last_spec {p : Program} (hlk : lookupFun p (t.c.fn "Last") = .ok (PtraryHeap.lastDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    callAt p d m (t.c.fn "Last") (argsV t.c o) = .ok (m, some (encPtr A.getLast?)) := by
  have hr1 := hr.1
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.pa.rep_glob hr1 hown) (op := "Last") (ps := [])
    (r := some t.c.eT) (ls := [u32L "_i", Ptrary.arrL t.c "_a"])
    (body := [ when (eq (t.c.rpf "n") (u32l 0)) [ret t.c.enul]
             , set (lv "_i") (sub (t.c.rpf "n") (u32l 1)), set (lv "_a") (t.c.rpf "elems"),
               ret (.rd (Ptrary.at_ "_a" "_i")) ]) rfl
    (by simp [u32L, Ptrary.arrL, LocalDef.zeroed, ConstInit]) (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_i", Ptrary.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; pa_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hl := t.pa.rep_len hr1
  have hzero : evalExpr (m.toStore loc) (eq (t.c.rpf "n") (u32l 0)) =
      .ok (.bool (UInt32.ofNat A.length == UInt32.ofNat 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.pa.rep_n hr1)) rfl rfl
  obtain ⟨m', v, hc, hv, rfl⟩ := callAt_some (P := fun m' v => v = encPtr A.getLast? ∧ m' = m) hlk hfr rfl (by
    refine ex_when hzero ?_
    by_cases hA : A = []
    · subst hA
      simp only [List.length_nil, beq_self_eq_true, if_true, List.cons_append, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩
    · have hpos : 0 < A.length := List.length_pos_iff.mpr hA
      have hne : (UInt32.ofNat A.length == UInt32.ofNat 0) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        exact absurd (ofNat_inj (by omega) (by decide) e) (by omega)
      rw [hne]
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      have hsub : evalExpr (m.toStore loc) (sub (t.c.rpf "n") (u32l 1)) =
          .ok (.u32 (UInt32.ofNat (A.length - 1))) := by
        refine ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.pa.rep_n hr1)) rfl ?_
        show Except.ok (Value.u32 (UInt32.ofNat A.length - (1 : Nat).toUInt32)) = _
        congr 2
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le, toNat_ofNat (by omega), toNat_ofNat (by omega)]
        · simp; omega
        · rw [UInt32.le_iff_toNat_le, toNat_ofNat (by omega)]; simp; omega
      refine s_var h_i hsub ?_
      have hx : (loc.set "_i" (.u32 (UInt32.ofNat (A.length - 1)))).get? "_i" =
          some (.u32 (UInt32.ofNat (A.length - 1))) := by
        rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [hw]; rfl
      refine ex_mono (t.pa.ex_at hr1 (by rw [Env.get?_set_ne _ (by decide)]; exact hpar)
        (by rw [Env.get?_set_ne _ (by decide)]; exact h_a) (by omega) hx) ?_
      rintro σ o' ⟨h1, h2⟩
      exact ⟨_, h1, by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl, h2⟩)
  rw [hv] at hc; exact hc

/-! ## The zero state, the frame -/

/-- **Zero is the empty array.** -/
theorem rep_zero {m : Mem} {o : Path} (h : Empty.ZeroOn m o (Empty.taryZ t.c)) : t.Rep m o [] :=
  t.rep_nil (t.pa.rep_zero h)

/-- What `Rep` reads: `Pa.repFp`, and the rows' `idx`. -/
def repFp (m : Mem) (o : Path) (A : List Path) (r : Path) : Prop :=
  t.pa.repFp m o A r ∨ ∃ x ∈ A, r = fldPath x t.ix

/-- **`Rep` reads only `repFp`.** -/
theorem rep_frame {m m' : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A)
    (hag : ∀ r, t.repFp m o A r → readMem m' r = readMem m r) : t.Rep m' o A :=
  ⟨t.pa.rep_frame hr.1 (fun r h => hag r (Or.inl h)), fun i hi => by
    show readMem m' (fldPath A[i] t.ix) = _
    rw [hag _ (Or.inr ⟨A[i], List.getElem_mem hi, rfl⟩)]; exact hr.2 i hi⟩

end Ph

end Amcc.Gen.PtraryC
