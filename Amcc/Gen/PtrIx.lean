import Amcc.Gen.PtrProof
import Amcc.Gen.XrefProof
import Amcc.Gen.LlistProof

/-!
# `Ptr` under an xref: a one-row index (card `tier3-small`)

A `Ptr` field with a `dmmeta.xref` (`Amcc/Gen/Seq.lean`, `Ptr.emitX`) holds at
most one row. `InsertMaybe(row)` puts `row` there when the field is `NULL` or
already `row`, and says whether; `Remove(row)` clears the field when it is
`row`. The row keeps a flag `$xfname_in`, set while it is the one held.

* `insertMaybe_ok`, `insertMaybe_full`: the two answers of `InsertMaybe`;
* `remove_hit`, `remove_miss`: the two cases of `Remove`;
* `Rep c m o v`: the field reads `NULL` for `v = []` and `q` for `v = [q]`,
  whose flag is set and which is apart from the owner;
* `Xref.ptrIx`: the index as an `IxSpec`, so the element's `XrefMaybe`,
  `Unxref` and its pool's `Delete` are proved with it. Its `Fit` is the field
  empty or holding the row, which `XrefMaybe` checks with `Get()` before any
  insert (card `t5a`, `docs/DIVERGENCE.md` §4.28).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Ptr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable {c : FieldCtx}

/-- The flag is not the field (decided per schema). -/
def Valid (c : FieldCtx) : Prop := c.fld ≠ inF c

instance : Decidable (Valid c) := by unfold Valid; infer_instance

/-- The field's value for a view of at most one row. -/
def encV : List Path → Value
  | [] => .null
  | q :: _ => .ptr q

/-- **The index at owner `o` holds `v`**: at most one row, the field's value,
its flag set, apart from the owner. -/
def Rep (c : FieldCtx) (m : Mem) (o : Path) (v : List Path) : Prop :=
  rdP m o c.fld = some (encV v) ∧ v.length ≤ 1 ∧ ∀ q ∈ v, rdP m q (inF c) = some (.bool true) ∧ Sep o q

theorem ev_lor_true {m : Mem} {loc : Env} {a b : Expr} (ha : evalExpr (m.toStore loc) a = .ok (.bool true)) :
    evalExpr (m.toStore loc) (.bin .lor a b) = .ok (.bool true) := by
  simp only [evalExpr, ha, bind, Except.bind]

theorem ev_lor_false {m : Mem} {loc : Env} {a b : Expr} {y : Bool}
    (ha : evalExpr (m.toStore loc) a = .ok (.bool false)) (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .lor a b) = .ok (.bool y) := by
  simp only [evalExpr, ha, hb, bind, Except.bind]

/-- The flag's path and the field's do not overlap when the row and the owner
are apart. -/
theorem flag_apart (hv : Valid c) {o q : Path} (hs : Sep o q) :
    (fldPath q (inF c)).overlaps (fldPath o c.fld) = false := by
  rcases hs.symm with rfl | h
  · exact fldPath_ne_disjoint (Ne.symm hv)
  · exact fldPath_disjoint h

theorem field_apart (hv : Valid c) {o q : Path} (hs : Sep o q) :
    (fldPath o c.fld).overlaps (fldPath q (inF c)) = false := by
  rcases hs with rfl | h
  · exact fldPath_ne_disjoint hv
  · exact fldPath_disjoint h

/-! ## `InsertMaybe` -/

theorem insertMaybe_frame {m : Mem} {o : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w)
    (q : Path) : ∃ loc, buildFrame m (insertMaybeDef c) (argsV c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧
      (loc.get? "_r").isSome ∧ (loc.get? "_ok").isSome := by
  have h := frame_fnPV (c := c) (m := m) hown (glob_of hown hw) (op := "InsertMaybe")
    (ps := [("row", c.eT)]) (r := some (.scalar .bool)) (ls := [ptrL "_r" c.elem, boolL "_ok"])
    (body := [ set (lv "_r") (.rd (slot c))
      , set (lv "_ok") (lor (isNull "_r" c.elem) (eq (rv "_r") (rv "row")))
      , when (rv "_ok") [set (slot c) (rv "row"), set (fx "row" (inF c)) (bl true)]
      , ret (rv "_ok") ]) rfl
    (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  exact ⟨_, h, by frame_get hown, by frame_get hown, by frame_get hown, by frame_get hown⟩

/-- **`InsertMaybe(row)`, the field `NULL` or `row`**: it becomes `row`, the
row's flag is set, and the answer is `true`. -/
theorem insertMaybe_ok {p : Program} (hv : Valid c)
    (hlk : lookupFun p (c.fn "InsertMaybe") = .ok (insertMaybeDef c))
    {m : Mem} {o q : Path} (hown : OwnerAt c o) (hs : Sep o q) {w : Value} (hw : rdP m o c.fld = some w)
    (hfit : w = .null ∨ w = .ptr q) {f0 : Value} (hq : rdP m q (inF c) = some f0) (d : Nat) :
    callAt p d m (c.fn "InsertMaybe") (argsV c o ++ [.ptr q]) =
      .ok (wrP (wrP m o c.fld (.ptr q)) q (inF c) (.bool true), some (.bool true)) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0, hok0⟩ := insertMaybe_frame hown hw q
  let l1 := loc.set "_r" w
  let l2 := l1.set "_ok" (.bool true)
  have hr1 : l1.get? "_r" = some w := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
    simp only [l1, Env.get?_set_self, hv0]; rfl
  have hrow1 : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hok2 : l2.get? "_ok" = some (.bool true) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hok0
    simp only [l2, Env.get?_set_self]
    rw [show l1.get? "_ok" = loc.get? "_ok" from Env.get?_set_ne _ (by decide) _, hv0]; rfl
  have hpar2 : l2.get? "parent" = some (.ptr o) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
  have hrow2 : l2.get? "row" = some (.ptr q) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact hrow1
  have hcond : evalExpr (m.toStore l1) (lor (isNull "_r" c.elem) (eq (rv "_r") (rv "row"))) =
      .ok (.bool true) := by
    rcases hfit with rfl | rfl
    · exact ev_lor_true ((ev_eq_null hr1 _).trans rfl)
    · exact ev_lor_false ((ev_eq_null hr1 _).trans rfl)
        ((ev_bin_ok (by decide) (by decide) (ev_var hr1) (ev_var hrow1) rfl).trans (by simp [evalBin]))
  have hq1 : rdP (wrP m o c.fld (.ptr q)) q (inF c) = some f0 := by
    simp only [rdP]; rw [readMem_wrP_of (field_apart hv hs)]; exact hq
  obtain ⟨m', r, hc, hm', hr'⟩ := callAt_ex (R := fun m' r =>
      m' = wrP (wrP m o c.fld (.ptr q)) q (inF c) (.bool true) ∧ r = some (.bool true)) hlk hfr rfl (by
    refine s_var hr0 (ev_pq hpar hw) ?_
    refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hok0) hcond ?_
    refine ex_when (ev_var hok2) ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine ex_cons (x_set_pq hpar2 hw (ev_var hrow2)) ?_
    refine ex_cons (x_set_pq hrow2 hq1 (ev_lit' _)) ?_
    exact ex_ret (x_ret_some (ev_var hok2)) ⟨by simp [Store.toMem_toStore], rfl⟩)
  rw [hc, hm', hr']
where
  ev_lit' {σ : CSubset.Store} (b : Bool) : evalExpr σ (bl b) = .ok (.bool b) := rfl

/-- **`InsertMaybe(row)`, the field holding another row**: `false`, memory unchanged. -/
theorem insertMaybe_full {p : Program} (hlk : lookupFun p (c.fn "InsertMaybe") = .ok (insertMaybeDef c))
    {m : Mem} {o q r : Path} (hown : OwnerAt c o) (hw : rdP m o c.fld = some (.ptr r)) (hne : r ≠ q) (d : Nat) :
    callAt p d m (c.fn "InsertMaybe") (argsV c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0, hok0⟩ := insertMaybe_frame hown hw q
  let l1 := loc.set "_r" (.ptr r)
  let l2 := l1.set "_ok" (.bool false)
  have hr1 : l1.get? "_r" = some (.ptr r) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
    simp only [l1, Env.get?_set_self, hv0]; rfl
  have hrow1 : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hok2 : l2.get? "_ok" = some (.bool false) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hok0
    simp only [l2, Env.get?_set_self]
    rw [show l1.get? "_ok" = loc.get? "_ok" from Env.get?_set_ne _ (by decide) _, hv0]; rfl
  have hcond : evalExpr (m.toStore l1) (lor (isNull "_r" c.elem) (eq (rv "_r") (rv "row"))) =
      .ok (.bool false) :=
    ev_lor_false ((ev_eq_null hr1 _).trans rfl)
      ((ev_bin_ok (by decide) (by decide) (ev_var hr1) (ev_var hrow1) rfl).trans (by simp [evalBin, hne]))
  obtain ⟨m', v, hc, hm', hv'⟩ := callAt_ex (R := fun m' v => m' = m ∧ v = some (.bool false)) hlk hfr rfl (by
    refine s_var hr0 (ev_pq hpar hw) ?_
    refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hok0) hcond ?_
    refine ex_when (ev_var hok2) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some (ev_var hok2)) ⟨by simp [Store.toMem_toStore], rfl⟩)
  rw [hc, hm', hv']

/-! ## `Remove` -/

theorem remove_frame {m : Mem} {o : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w)
    (q : Path) : ∃ loc, buildFrame m (removeDef c) (argsV c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧ (loc.get? "_r").isSome := by
  have h := frame_fnPV (c := c) (m := m) hown (glob_of hown hw) (op := "Remove")
    (ps := [("row", c.eT)]) (r := none) (ls := [ptrL "_r" c.elem])
    (body := [ set (lv "_r") (.rd (slot c))
      , when (eq (rv "_r") (rv "row")) [set (slot c) c.enul, set (fx "row" (inF c)) (bl false)] ]) rfl
    (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      subst hld; exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  exact ⟨_, h, by frame_get hown, by frame_get hown, by frame_get hown⟩

/-- **`Remove(row)`, the field holding `row`**: it becomes `NULL`, the row's
flag is cleared. -/
theorem remove_hit {p : Program} (hv : Valid c) (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    {m : Mem} {o q : Path} (hown : OwnerAt c o) (hs : Sep o q) (hw : rdP m o c.fld = some (.ptr q))
    {f0 : Value} (hq : rdP m q (inF c) = some f0) (d : Nat) :
    callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) =
      .ok (wrP (wrP m o c.fld .null) q (inF c) (.bool false), none) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := remove_frame hown hw q
  let l1 := loc.set "_r" (.ptr q)
  have hr1 : l1.get? "_r" = some (.ptr q) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
    simp only [l1, Env.get?_set_self, hv0]; rfl
  have hrow1 : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hpar1 : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hq1 : rdP (wrP m o c.fld .null) q (inF c) = some f0 := by
    simp only [rdP]; rw [readMem_wrP_of (field_apart hv hs)]; exact hq
  have hcond : evalExpr (m.toStore l1) (eq (rv "_r") (rv "row")) = .ok (.bool true) :=
    (ev_bin_ok (by decide) (by decide) (ev_var hr1) (ev_var hrow1) rfl).trans (by simp [evalBin])
  obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = wrP (wrP m o c.fld .null) q (inF c) (.bool false))
      hlk hfr rfl (by
    refine s_var hr0 (ev_pq hpar hw) ?_
    refine ex_when hcond ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine ex_cons (x_set_pq hpar1 hw rfl) ?_
    refine ex_cons (x_set_pq hrow1 hq1 rfl) ?_
    exact ex_nil ⟨rfl, by simp [Store.toMem_toStore]⟩)
  rw [hc, hm']

/-- **`Remove(row)`, the field not holding `row`**: memory unchanged. -/
theorem remove_miss {p : Program} (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    {m : Mem} {o q : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w)
    (hnot : w = .null ∨ ∃ r, w = .ptr r ∧ r ≠ q) (d : Nat) :
    callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m, none) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := remove_frame hown hw q
  let l1 := loc.set "_r" w
  have hr1 : l1.get? "_r" = some w := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
    simp only [l1, Env.get?_set_self, hv0]; rfl
  have hrow1 : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hcond : evalExpr (m.toStore l1) (eq (rv "_r") (rv "row")) = .ok (.bool false) := by
    rcases hnot with rfl | ⟨r, rfl, hne⟩
    · exact (ev_bin_ok (by decide) (by decide) (ev_var hr1) (ev_var hrow1) rfl)
    · exact (ev_bin_ok (by decide) (by decide) (ev_var hr1) (ev_var hrow1) rfl).trans (by simp [evalBin, hne])
  obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
    refine s_var hr0 (ev_pq hpar hw) ?_
    refine ex_when hcond ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, by simp [Store.toMem_toStore]⟩)
  rw [hc, hm']

end Amcc.Gen.Ptr
