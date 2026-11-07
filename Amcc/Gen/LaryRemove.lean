import Amcc.Gen.LaryC

/-!
# `Lary`: `RemoveLast` and `RemoveAll`

Removing writes only the owner's `n`: the levels stay (as in `amc`), so the
next `AllocMem` reuses the slots. When the element has xrefs, `RemoveLast`
first calls `<E>_Unxref` on the last row; its theorem then starts from
whatever that call left (`removeLast_after`, as `Tpool.delete_after` does),
and `RemoveAll`, which runs `RemoveLast` `n` times, from what every such call
leaves (`removeAll_after`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Lary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Tary (Row leaves zrow Arr elemP)

variable {c : FieldCtx} {structs : List StructDef}

theorem dropLast_prefix (es : List Row) : es.dropLast <+: es := by
  have := List.take_prefix (es.length - 1) es
  rwa [← List.dropLast_eq_take] at this

theorem ev_n_pos {m : Mem} {loc : Env} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) (hpar : loc.get? "parent" = some (.ptr o)) :
    evalExpr (m.toStore loc) (lt (u32l 0) (c.rpf "n")) = .ok (.bool (decide (0 < es.length))) := by
  refine (ev_bin_ok (by decide) (by decide) rfl (ev_pq hpar hr.n) rfl).trans ?_
  have := hr.len32
  congr 2
  exact decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, this]; simp)

theorem ev_n_sub {m : Mem} {loc : Env} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) (hpar : loc.get? "parent" = some (.ptr o)) (h : 0 < es.length) :
    evalExpr (m.toStore loc) (sub (c.rpf "n") (u32l 1)) = .ok (.u32 (UInt32.ofNat es.dropLast.length)) := by
  refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) rfl rfl).trans ?_
  rw [List.length_dropLast, show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl,
    u32_sub h (by have := hr.bound; simp [maxRows] at this; omega)]

/-- **`RemoveLast()`**, for a row type with no xrefs: the last row goes (none
when empty); only `n` is written. -/
theorem removeLast_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c none))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o) = .ok (m', none) ∧
      RepL c structs m' o Ls es.dropLast ∧ PWrites (· = fldPath o (nF c)) m m' := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveLast") (r := none)
    (body := [when (lt (u32l 0) (c.rpf "n")) [set (c.pf "n") (sub (c.rpf "n") (u32l 1))]]) rfl
  change buildFrame m (removeLastDef c none) (argsV c o) = .ok loc at hfr
  refine callAt_none (P := fun m' => RepL c structs m' o Ls es.dropLast ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  refine ex_when (ev_n_pos hr hpar) ?_
  by_cases h : 0 < es.length
  · simp only [h, decide_true, if_true, List.cons_append, List.nil_append]
    refine ex_cons (x_set_pq hpar hr.n (ev_n_sub hr hpar h)) (ex_nil ⟨rfl, ?_, ?_⟩)
    · simpa using hr.wrN (dropLast_prefix es)
    · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _
  · have he : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he
    simp only [List.length_nil, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, by simpa using hr, PWrites.refl _ m⟩

/-- **`RemoveLast()` on an empty array** (a row type with xrefs): nothing. -/
theorem removeLast_empty {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (he : es.length = 0) (d : Nat) :
    callAt p d m (c.fn "RemoveLast") (argsV c o) = .ok (m, none) := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "RemoveLast") (r := none)
    (body := [ when (lt (u32l 0) (c.rpf "n"))
      [ callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), call u [rv "_r"]
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
    refine ex_when (ev_n_pos hr hpar) ?_
    simp only [he, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- **`RemoveLast()`**, for a row type with xrefs, on a non-empty array: from
whatever its `Unxref` call on the last row (`atL Ls (|es| - 1)`) leaves —
`m1`, where the array still holds as many rows `es1` (what `xref`'s theorem
provides) — the last row goes; then only `n` is written. -/
theorem removeLast_after {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m m1 : Mem} {o : Path} {Ls : List Nat} {es es1 : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (hne : 0 < es.length) {d : Nat}
    (hu : callAt p d m u [atL Ls (es.length - 1)] = .ok (m1, none))
    (hr1 : RepL c structs m1 o Ls es1) (hlen : es1.length = es.length) :
    ∃ m', callAt p (d + 1) m (c.fn "RemoveLast") (argsV c o) = .ok (m', none) ∧
      RepL c structs m' o Ls es1.dropLast ∧ PWrites (· = fldPath o (nF c)) m1 m' := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "RemoveLast") (r := none)
    (body := [ when (lt (u32l 0) (c.rpf "n"))
      [ callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), call u [rv "_r"]
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  refine callAt_none (P := fun m' => RepL c structs m' o Ls es1.dropLast ∧ PWrites (· = fldPath o (nF c)) m1 m')
    hlk hfr rfl ?_
  refine ex_when (ev_n_pos hr hpar) ?_
  simp only [hne, decide_true, if_true, List.cons_append, List.nil_append]
  have hsub := ev_n_sub hr hpar hne
  rw [List.length_dropLast] at hsub
  have hq := qFind_spec hlkQ hown hr (UInt32.ofNat (es.length - 1)) (by
    rw [Tary.u32_toNat (by have := hr.bound; simp [maxRows] at this; omega)]; omega) d
  rw [Tary.u32_toNat (by have := hr.bound; simp [maxRows] at this; omega)] at hq
  refine ex_call_to h_r (Tary.args_eval_e (c := c) hpar hsub) hq ?_
  refine ex_call (args1 (ev_var (get_set_self' h_r))) hu ?_
  have hpar' : (loc.set "_r" (atL Ls (es.length - 1))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hsub1 := ev_n_sub hr1 hpar' (by omega)
  refine ex_cons (x_set_pq hpar' hr1.n hsub1) (ex_nil ⟨rfl, ?_, ?_⟩)
  · simpa using hr1.wrN (dropLast_prefix es1)
  · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m1).wrP (q := o) (f := nF c) rfl _

/-- **`RemoveAll()`**, for a row type with no xrefs: no rows; only `n` is
written (the levels stay). -/
theorem removeAll_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c none))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveAll") (argsV c o) = .ok (m', none) ∧
      RepL c structs m' o Ls [] ∧ PWrites (· = fldPath o (nF c)) m m' := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveAll") (r := none)
    (body := [set (c.pf "n") (u32l 0)]) rfl
  change buildFrame m (removeAllDef c none) (argsV c o) = .ok loc at hfr
  refine callAt_none (P := fun m' => RepL c structs m' o Ls [] ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  refine ex_cons (x_set_pq hpar hr.n (ev_lit_u32 _)) (ex_nil ⟨rfl, ?_, ?_⟩)
  · simpa using hr.wrN (List.nil_prefix (l := es))
  · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _

/-- **`RemoveAll()`**, for a row type with xrefs: given that `Unxref` on the
last row of any non-empty array leaves an array of as many rows (what
`xref`'s theorem provides), every row goes. -/
theorem removeAll_after {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c (some u)))
    (hlkR : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) {d : Nat}
    (hU : ∀ (m : Mem) (es : List Row), RepL c structs m o Ls es → 0 < es.length →
      ∃ m1 es1, callAt p d m u [atL Ls (es.length - 1)] = .ok (m1, none) ∧
        RepL c structs m1 o Ls es1 ∧ es1.length = es.length) :
    ∃ m', callAt p (d + 2) m (c.fn "RemoveAll") (argsV c o) = .ok (m', none) ∧ RepL c structs m' o Ls [] := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [u32L "_i", u32L "_k"]) (op := "RemoveAll") (r := none)
    (body := [ set (lv "_k") (c.rpf "n"), .forN "_i" (.var "_k") (blk [call (c.fn "RemoveLast") c.args]) ])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, set, lv]) (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_i", u32L "_k"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_k : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; frame_get hown
  refine callAt_none (P := fun m' => RepL c structs m' o Ls []) hlk hfr rfl ?_
  refine s_var h_k (ev_pq hpar hr.n) ?_
  have hk : (loc.set "_k" (.u32 (UInt32.ofNat es.length))).get? "_k" = some (.u32 (UInt32.ofNat es.length)) :=
    get_set_self' h_k
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mi li esi, σ = mi.toStore li ∧ RepL c structs mi o Ls esi ∧ esi.length + t = es.length ∧
      li.get? "parent" = some (.ptr o)
  refine ex_forN_inv (n := es.length) (by simp [evalIndex, Store.getLocal, Mem.toStore, hk, hr.len32]) I ?_ ?_ ?_
  · rintro t σ ht ⟨mi, li, esi, rfl, hri, hlen, hpi⟩
    rw [toStore_setLocal]
    have hpos : 0 < esi.length := by omega
    obtain ⟨m1, es1, hu, hr1, hl1⟩ := hU mi esi hri hpos
    obtain ⟨m2, hc, hr2, -⟩ := removeLast_after hlkR hlkQ hown hri hpos hu hr1 hl1
    have hpi' : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpi
    have hargs : c.args.mapM (evalExpr (mi.toStore (li.set "_i" (.u32 (UInt32.ofNat t))))) = .ok (argsV c o) := by
      unfold FieldCtx.args argsV
      cases c.glob with
      | none => exact mapM_evalExpr_cons (ev_var hpi') rfl
      | some _ => rfl
    refine ex_call hargs hc (ex_nil ⟨rfl, m2, _, es1.dropLast, rfl, hr2, ?_, hpi'⟩)
    rw [List.length_dropLast]; omega
  · exact ⟨m, _, es, rfl, hr, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hpar⟩
  · rintro σ' ⟨mi, li, esi, rfl, hri, hlen, -⟩
    rw [toStore_setLocal]
    have he : esi = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he
    exact ex_nil ⟨rfl, hri⟩

end Amcc.Gen.Lary
