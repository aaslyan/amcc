import Amcc.Gen.Ptrary
import Amcc.Gen.BheapProof

/-!
# `Ptrary` in memory, and its readers (card `ptrary`)

What the memory of a `Ptrary` field holds (`Amcc/Gen/Ptrary.lean`), and the
functions that only read it.

* `Pa`: a field and whether it is `unique:Y`.
* `Arr m b L A`: block `b` holds `L` pointers, the first `|A|` of them `A`.
* `Rep m o A`: at owner `o` the rows `A`, in order: `n` is `|A|`, `max` the
  block's length (`0` with no block yet), `elems` the block; with
  `unique:Y`, no row twice, every row's flag set, and the owner and the rows
  separate. A `unique:N` array reads nothing of its rows.
* `n_spec`, `emptyQ_spec`, `inAryQ_spec`, `find_spec`, `qFind_spec`,
  `qLast_spec`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj)

/-- One `Ptrary` field: its context and its uniqueness. -/
structure Pa where
  c : FieldCtx
  uniq : Bool
  deriving Repr

/-- The frame of a `Ptrary` function, looked up. -/
macro "pa_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf); (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, nlv, initV, ptrL, u32L, u64L, boolL, nul, LocalDef.zeroed, Ptrary.arrL]))

theorem ex_mono {p : Program} {cc : Cl} {ss : List Stmt} {σ : CSubset.Store} {Q Q' : CSubset.Store → Outcome → Prop}
    (h : Ex p cc ss σ Q) (hq : ∀ σ' o, Q σ' o → Q' σ' o) : Ex p cc ss σ Q' := by
  obtain ⟨σ', o, h1, h2⟩ := h; exact ⟨σ', o, h1, hq _ _ h2⟩

/-- **The array**: block `b` holds `L` pointers, the first `|A|` of them `A`. -/
def Arr (m : Mem) (b L : Nat) (A : List Path) : Prop :=
  ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ vs.length = L ∧ (∀ v ∈ vs, IsPtrV v) ∧ A.length ≤ L ∧
    ∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])

namespace Pa

variable (t : Pa)

abbrev eE : Ident := t.c.pfN "elems"
abbrev nN : Ident := t.c.pfN "n"
abbrev mX : Ident := t.c.pfN "max"
abbrev inl : Ident := Ptrary.inF t.c

/-- The owner's three. -/
def parFields : List Ident := [t.eE, t.nN, t.mX]

/-- **A usable field**: its names are distinct. Decidable, checked per schema. -/
def Valid : Prop := (t.inl :: t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- **Memory `m` holds the rows `A`, in order, at owner `o`.** -/
def Rep (m : Mem) (o : Path) (A : List Path) : Prop :=
  ∃ mx, rdP m o t.nN = some (.u32 (UInt32.ofNat A.length)) ∧ rdP m o t.mX = some (.u32 (UInt32.ofNat mx)) ∧
    ((mx = 0 ∧ rdP m o t.eE = some .null) ∨
     (0 < mx ∧ ∃ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ Arr m b mx A ∧ o.root ≠ .blk b)) ∧
    A.length ≤ mx ∧ mx ≤ 2 ^ 30 ∧
    (t.uniq = true → A.Nodup ∧ (∀ r ∈ A, rdP m r t.inl = some (.bool true)) ∧ SepOn o A)

/-- The block the owner points at. -/
def blkW (m : Mem) (o : Path) (w : Path) : Prop := ∃ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

/-- **What an operation writes**: the owner's fields, the flags of the rows
`R`, and the block the owner points at. -/
def opW (m : Mem) (o : Path) (R : Path → Prop) (w : Path) : Prop :=
  (∃ f ∈ t.parFields, w = fldPath o f) ∨ (∃ x, R x ∧ w = fldPath x t.inl) ∨ t.blkW m o w

/-! ## Names -/

theorem Valid.inl_par (hv : t.Valid) {g : Ident} (hg : g ∈ t.parFields) : t.inl ≠ g := by
  intro e; subst e; unfold Valid at hv; exact (List.nodup_cons.mp hv).1 hg

theorem Valid.par (hv : t.Valid) : t.eE ≠ t.nN ∧ t.eE ≠ t.mX ∧ t.nN ≠ t.mX := by
  have h := (List.nodup_cons.mp hv).2
  simp only [parFields, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨fun e => h.1 (Or.inl e), fun e => h.1 (Or.inr e), fun e => h.2.1 e⟩

/-! ## Facts of the representation -/

theorem rep_glob {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) (hown : OwnerAt t.c o) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  obtain ⟨_, hnN, -⟩ := hr
  intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN

theorem rep_n {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) :
    rdP m o t.nN = some (.u32 (UInt32.ofNat A.length)) := hr.choose_spec.1

theorem rep_len {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) : A.length ≤ 2 ^ 30 := by
  obtain ⟨mx, -, -, -, h1, h2, -⟩ := hr; omega

/-- A non-empty array has its block. -/
theorem rep_blk {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) (hA : 0 < A.length) :
    ∃ b vs, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧
      ∀ i (h : i < A.length), vs[i]? = some (.ptr A[i]) := by
  obtain ⟨mx, -, -, hc, hle, -⟩ := hr
  rcases hc with ⟨h0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, -, -, -, hcs⟩, -⟩
  · omega
  · exact ⟨b, vs, hE, hvs, hcs⟩

/-- A row of a `unique:Y` array has its flag set. -/
theorem rep_flag {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) (hu : t.uniq = true) {q : Path}
    (hq : q ∈ A) : rdP m q t.inl = some (.bool true) := by
  obtain ⟨_, -, -, -, -, -, h⟩ := hr
  exact (h hu).2.1 q hq

/-! ## `N`, `EmptyQ`, `InAryQ` -/

/-- **`N()`**: the number of rows; nothing is written. -/
theorem n_spec {p : Program} (hlk : lookupFun p (t.c.fn "N") = .ok (Ptrary.nDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat A.length))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (t.c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar (t.rep_n hr)) d

/-- **`EmptyQ()`**: whether there is no row; nothing is written. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "EmptyQ") = .ok (Ptrary.emptyQDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    callAt p d m (t.c.fn "EmptyQ") (argsV t.c o) = .ok (m, some (.bool A.isEmpty)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (t.c.rpf "n") (u32l 0))]) rfl
  refine callAt_ret_read hlk hfr rfl (ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.rep_n hr)) rfl ?_) d
  have hl := t.rep_len hr
  show Except.ok (Value.bool (UInt32.ofNat A.length == UInt32.ofNat 0)) = _
  cases A with
  | nil => rfl
  | cons a A =>
    have : (UInt32.ofNat (A.length + 1) == UInt32.ofNat 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := ofNat_inj (by simp at hl; omega) (by decide) e; omega
    simp only [List.length_cons, List.isEmpty_cons]; rw [this]

/-- **`InAryQ(q)`**: the row's flag; nothing is written. -/
theorem inAryQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "InAryQ") = .ok (Ptrary.inAryQDef t.c))
    {m : Mem} {q : Path} {v : Value} (hq : rdP m q t.inl = some v) (d : Nat) :
    callAt p d m (t.c.fn "InAryQ") [.ptr q] = .ok (m, some v) :=
  callAt_ret_read hlk row_frame rfl (ev_pq rfl hq) d

/-! ## `Find`, `qFind`, `qLast` -/

/-- The last statements of the three: `_a = elems`, then `(*_a)[_i]`, with
`_i` holding `k < |A|`. -/
theorem ex_at {p : Program} {cc : Cl} {m : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A) {loc : Env}
    (hpar : loc.get? "parent" = some (.ptr o)) (ha : (loc.get? "_a").isSome) {k : Nat} (hk : k < A.length)
    (hi : loc.get? "_i" = some (.u32 (UInt32.ofNat k))) :
    Ex p cc [set (lv "_a") (t.c.rpf "elems"), ret (.rd (Ptrary.at_ "_a" "_i"))] (m.toStore loc)
      (fun σ o' => outV o' = some (.ptr A[k]) ∧ σ.toMem = m) := by
  obtain ⟨b, vs, hE, hvs, hcs⟩ := t.rep_blk hr (by omega)
  refine s_var ha (ev_pq hpar hE) ?_
  have h1a : (loc.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
    rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
  have hl := t.rep_len hr
  refine ex_ret (x_ret_some (ev_idx h1a (by rw [Env.get?_set_ne _ (by decide)]; exact hi)
    (by rw [← ThashC.readMem_root]; exact hvs) (by rw [toNat_ofNat (by omega)]; exact hcs k hk))) ⟨rfl, rfl⟩

/-- **`Find(i)`**: row `i`, or `NULL` past the last; nothing is written. -/
theorem find_spec {p : Program} (hlk : lookupFun p (t.c.fn "Find") = .ok (Ptrary.findDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (i : UInt32) (d : Nat) :
    callAt p d m (t.c.fn "Find") (argsV t.c o ++ [.u32 i]) = .ok (m, some (encPtr A[i.toNat]?)) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Find") (ps := [("i", .scalar .u32)])
    (r := some t.c.eT) (ls := [u32L "_i", Ptrary.arrL t.c "_a"])
    (body := [ when (le (t.c.rpf "n") (rv "i")) [ret t.c.enul]
             , set (lv "_i") (rv "i"), set (lv "_a") (t.c.rpf "elems"), ret (.rd (Ptrary.at_ "_a" "_i")) ]) rfl
    (by simp [u32L, Ptrary.arrL, LocalDef.zeroed, ConstInit]) (vs := [.u32 i]) rfl
  generalize hloc : frameOfV t.c o [("i", .scalar .u32)] [.u32 i] [u32L "_i", Ptrary.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have hiv : loc.get? "i" = some (.u32 i) := by rw [← hloc]; pa_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; pa_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hl := t.rep_len hr
  have hle : evalExpr (m.toStore loc) (le (t.c.rpf "n") (rv "i")) = .ok (.bool (decide (A.length ≤ i.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.rep_n hr)) (ev_var hiv) rfl).trans ?_
    simp [UInt32.le_iff_toNat_le, toNat_ofNat (show A.length < 2 ^ 32 by omega)]
  obtain ⟨m', v, hc, hv, rfl⟩ := callAt_some (P := fun m' v => v = encPtr A[i.toNat]? ∧ m' = m) hlk hfr rfl (by
    refine ex_when hle ?_
    by_cases hlt : i.toNat < A.length
    · simp only [show decide (A.length ≤ i.toNat) = false by simp; omega, Bool.false_eq_true, if_false,
        List.nil_append]
      refine s_var h_i (ev_var hiv) ?_
      have hx : (loc.set "_i" (.u32 i)).get? "_i" = some (.u32 (UInt32.ofNat i.toNat)) := by
        rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [hw]; simp
      refine ex_mono (t.ex_at hr (by rw [Env.get?_set_ne _ (by decide)]; exact hpar)
        (by rw [Env.get?_set_ne _ (by decide)]; exact h_a) hlt hx) ?_
      rintro σ o' ⟨h1, h2⟩
      exact ⟨_, h1, by rw [List.getElem?_eq_getElem hlt]; rfl, h2⟩
    · simp only [show decide (A.length ≤ i.toNat) = true by simp; omega, if_true, List.cons_append,
        List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, by rw [List.getElem?_eq_none (by omega)]; rfl, rfl⟩)
  rw [hv] at hc; exact hc

/-- **`qFind(i)`**, `i < |A|`: row `i`; nothing is written. -/
theorem qFind_spec {p : Program} (hlk : lookupFun p (t.c.fn "qFind") = .ok (Ptrary.qFindDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (i : UInt32)
    (hi : i.toNat < A.length) (d : Nat) :
    callAt p d m (t.c.fn "qFind") (argsV t.c o ++ [.u32 i]) = .ok (m, some (.ptr A[i.toNat])) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "qFind") (ps := [("i", .scalar .u32)])
    (r := some t.c.eT) (ls := [u32L "_i", Ptrary.arrL t.c "_a"])
    (body := [set (lv "_i") (rv "i"), set (lv "_a") (t.c.rpf "elems"), ret (.rd (Ptrary.at_ "_a" "_i"))]) rfl
    (by simp [u32L, Ptrary.arrL, LocalDef.zeroed, ConstInit]) (vs := [.u32 i]) rfl
  generalize hloc : frameOfV t.c o [("i", .scalar .u32)] [.u32 i] [u32L "_i", Ptrary.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have hiv : loc.get? "i" = some (.u32 i) := by rw [← hloc]; pa_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; pa_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
  obtain ⟨m', v, hc, hv, rfl⟩ := callAt_some (P := fun m' v => v = .ptr A[i.toNat] ∧ m' = m) hlk hfr rfl (by
    refine s_var h_i (ev_var hiv) ?_
    have hx : (loc.set "_i" (.u32 i)).get? "_i" = some (.u32 (UInt32.ofNat i.toNat)) := by
      rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [hw]; simp
    refine ex_mono (t.ex_at hr (by rw [Env.get?_set_ne _ (by decide)]; exact hpar)
      (by rw [Env.get?_set_ne _ (by decide)]; exact h_a) hi hx) ?_
    rintro σ o' ⟨h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩)
  rw [hv] at hc; exact hc

/-- **`qLast()`**, `A` not empty: the last row; nothing is written. -/
theorem qLast_spec {p : Program} (hlk : lookupFun p (t.c.fn "qLast") = .ok (Ptrary.qLastDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hne : A ≠ []) (d : Nat) :
    callAt p d m (t.c.fn "qLast") (argsV t.c o) = .ok (m, some (.ptr (A.getLast hne))) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "qLast") (ps := [])
    (r := some t.c.eT) (ls := [u32L "_i", Ptrary.arrL t.c "_a"])
    (body := [set (lv "_i") (sub (t.c.rpf "n") (u32l 1)), set (lv "_a") (t.c.rpf "elems"),
      ret (.rd (Ptrary.at_ "_a" "_i"))]) rfl
    (by simp [u32L, Ptrary.arrL, LocalDef.zeroed, ConstInit]) (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_i", Ptrary.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; pa_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hl := t.rep_len hr
  have hpos : 0 < A.length := List.length_pos_iff.mpr hne
  have hsub : evalExpr (m.toStore loc) (sub (t.c.rpf "n") (u32l 1)) = .ok (.u32 (UInt32.ofNat (A.length - 1))) := by
    refine ev_bin_ok (by decide) (by decide) (ev_pq hpar (t.rep_n hr)) rfl ?_
    show Except.ok (Value.u32 (UInt32.ofNat A.length - (1 : Nat).toUInt32)) = _
    congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le, toNat_ofNat (by omega), toNat_ofNat (by omega)]
    · simp; omega
    · rw [UInt32.le_iff_toNat_le, toNat_ofNat (by omega)]; simp; omega
  obtain ⟨m', v, hc, hv, rfl⟩ := callAt_some (P := fun m' v => v = .ptr (A.getLast hne) ∧ m' = m) hlk hfr rfl (by
    refine s_var h_i hsub ?_
    have hx : (loc.set "_i" (.u32 (UInt32.ofNat (A.length - 1)))).get? "_i" =
        some (.u32 (UInt32.ofNat (A.length - 1))) := by
      rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [hw]; rfl
    refine ex_mono (t.ex_at hr (by rw [Env.get?_set_ne _ (by decide)]; exact hpar)
      (by rw [Env.get?_set_ne _ (by decide)]; exact h_a) (by omega) hx) ?_
    rintro σ o' ⟨h1, h2⟩
    exact ⟨_, h1, by rw [List.getLast_eq_getElem], h2⟩)
  rw [hv] at hc; exact hc

end Pa

end Amcc.Gen.PtraryC
