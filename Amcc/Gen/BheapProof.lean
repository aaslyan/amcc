import Amcc.Gen.BheapRem

/-!
# `Bheap`: `First`, `RemoveFirst`, `N`, `InBheapQ`

The readers and `RemoveFirst`, on `Bh.Rep`:

* `first_spec`: `First` returns `NULL` for the empty set, otherwise a row of
  the set whose key is a minimum (the heap's root, `BheapModel.heap_min`);
  nothing is written.
* `removeFirst_spec`: `First`, then `Remove` of that row.
* `n_spec`: the number of rows. `inBheapQ_spec`: the row's flag.

With `insert_spec` (`BheapIns`), `remove_spec` (`BheapRem`) and
`reserve_spec` (`BheapGrow`) these are the call specifications of every
`Bheap` function; `Upheap` and `Downheap` are proved inside them
(`BheapUp`, `BheapDown`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)

theorem args_nil {c : FieldCtx} {o : Path} {m : Mem} {loc : Env} (hpar : c.glob = none → loc.get? "parent" = some (.ptr o)) :
    c.args.mapM (evalExpr (m.toStore loc)) = .ok (argsV c o) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hpar hc)) rfl
  | some _ => rfl

theorem args_lit' {c : FieldCtx} {o : Path} {m : Mem} {loc : Env}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o)) (e : Expr) {v : Value}
    (he : evalExpr (m.toStore loc) e = .ok v) :
    (c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

namespace Bh

variable (t : Bh)

theorem rep_glob {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hown : OwnerAt t.c o) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  obtain ⟨_, _, hnN, -⟩ := hr
  intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN

/-- **`N()`**: the number of rows; nothing is written. -/
theorem n_spec {p : Program} (hlk : lookupFun p (t.c.fn "N") = .ok (Bheap.nDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat rs.length))) := by
  have hn : rdP m o t.nN = some (.u32 (UInt32.ofNat rs.length)) := by
    obtain ⟨hs, _, h, -, -, -, -, hperm, -⟩ := hr; rw [h, hperm.length_eq]
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (t.c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hn) d

/-- **`InBheapQ(q)`**: the row's flag (`true` for a row of the set, `false`
for a ready one); nothing is written. -/
theorem inBheapQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "InBheapQ") = .ok (Bheap.inQDef t.c))
    {m : Mem} {q : Path} {v : Value} (hq : rdP m q t.inl = some v) (d : Nat) :
    callAt p d m (t.c.fn "InBheapQ") [.ptr q] = .ok (m, some v) :=
  callAt_ret_read hlk row_frame rfl (ev_pq rfl hq) d

/-- A row of the set has its flag set. -/
theorem rep_flag {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) :
    rdP m q t.inl = some (.bool true) := by
  obtain ⟨hs, _, -, -, -, -, -, hperm, -, hfl, -⟩ := hr
  exact hfl q (hperm.mem_iff.mpr hq)

/-- `First`'s statements. -/
def firstSS : List Stmt :=
  [ when (eq (t.c.rpf "n") (u32l 0)) [ret t.c.enul]
  , set (lv "_a") (t.c.rpf "elems"), ret (.rd (Bheap.at_ "_a" "_z")) ]

theorem first_body : (Bheap.firstDef t.c).body = Stmt.block t.firstSS := rfl

/-- **`First()`**: `NULL` for the empty set, otherwise a row of the set whose
key is at most every row's; nothing is written. -/
theorem first_spec {p : Program} (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    ∃ w, callAt p d m (t.c.fn "First") (argsV t.c o) = .ok (m, some w) ∧
      ((rs = [] ∧ w = .null) ∨ (∃ q ∈ rs, w = .ptr q ∧ ∀ r ∈ rs, t.kf m q ≤ t.kf m r)) := by
  have hg := t.rep_glob hr hown
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "First") (ps := []) (r := some t.c.eT)
    (ls := [u32L "_z", Bheap.arrL t.c "_a"]) (body := t.firstSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_z", Bheap.arrL t.c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have hz : loc0.get? "_z" = some (.u32 (UInt32.ofNat 0)) := by rw [← hloc]; bh_get hown
  have ha : (loc0.get? "_a").isSome := by rw [← hloc]; bh_get hown
  have hn0 := ev_lt_u32 (m := m) (loc := loc0) (ev_pq hpar hnN) (rfl : evalExpr _ (u32l 0) = .ok (.u32 (UInt32.ofNat 0)))
  have hzero : evalExpr (m.toStore loc0) (eq (t.c.rpf "n") (u32l 0)) = .ok (.bool (UInt32.ofNat hs.length == UInt32.ofNat 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hnN) rfl rfl
  by_cases h0 : hs.length = 0
  · have hs0 : hs = [] := List.eq_nil_of_length_eq_zero h0
    have hrs : rs = [] := (List.Perm.nil_eq (hs0 ▸ hperm)).symm
    refine ⟨.null, callAt_val hlk hfr t.first_body ?_, Or.inl ⟨hrs, rfl⟩⟩
    rw [h0, beq_self_eq_true] at hzero
    exact ex_when hzero (ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩)
  · have hne : (UInt32.ofNat hs.length == UInt32.ofNat 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; exact h0 (ofNat_inj (by omega) (by decide) e)
    rw [hne] at hzero
    rcases hcase with ⟨hm0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, -, -, -, hcs⟩, -⟩
    · omega
    have hpos : 0 < hs.length := by omega
    refine ⟨.ptr hs[0], callAt_val hlk hfr t.first_body ?_, Or.inr ⟨hs[0], hperm.mem_iff.mp (List.getElem_mem hpos), rfl,
      fun r hr => BheapModel.heap_min _ hheap (List.getElem?_eq_getElem hpos) r (hperm.mem_iff.mpr hr)⟩⟩
    refine ex_when hzero ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    refine s_var ha (ev_pq hpar hE) ?_
    have h1a : (loc0.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
    refine ex_ret (x_ret_some (ev_idx h1a
      (by rw [Env.get?_set_ne _ (by decide)]; exact hz) (by rw [← ThashC.readMem_root]; exact hvs)
      (by rw [toNat_ofNat (by decide)]; exact (hcs 0 hpos (by omega)).1))) ⟨rfl, rfl⟩

/-- `RemoveFirst`'s frame: under the root its body names no `parent`, so it has none. -/
theorem rf_frame {m : Mem} {o : Path} :
    ∃ loc0, buildFrame m (Bheap.removeFirstDef t.c) (argsV t.c o) = .ok loc0 ∧
      (t.c.glob = none → loc0.get? "parent" = some (.ptr o)) ∧ loc0.get? "_r" = some .null := by
  unfold argsV
  cases hc : t.c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("_r", .null)], ?_, fun _ => rfl, rfl⟩
    simp [buildFrame, Bheap.removeFirstDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, ptrL, nul,
      FieldCtx.eT, ptrT]
    rfl
  | some g =>
    refine ⟨[("_r", .null)], ?_, (fun h => by cases h), rfl⟩
    simp [buildFrame, Bheap.removeFirstDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, ptrL, nul,
      FieldCtx.args, blk, Stmt.block, Stmt.when, when, stmtMentions, exprMentions, lvalMentions, call, callTo, ret, notNull,
      ne, rv]
    rfl

/-- `RemoveFirst`'s statements. -/
def removeFirstSS : List Stmt :=
  [ callTo "_r" (t.c.fn "First") t.c.args
  , when (notNull "_r" t.c.elem) [call (t.c.fn "Remove") (t.c.args ++ [rv "_r"])]
  , ret (rv "_r") ]

theorem removeFirst_body : (Bheap.removeFirstDef t.c).body = Stmt.block t.removeFirstSS := rfl

/-- **`RemoveFirst()`**: `NULL` for the empty set, the memory as it was;
otherwise a row of the set whose key is at most every row's, taken out as
`Remove` takes it. -/
theorem removeFirst_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveFirst") = .ok (Bheap.removeFirstDef t.c))
    (hlkF : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    ∃ m' w, callAt p (d + 2) m (t.c.fn "RemoveFirst") (argsV t.c o) = .ok (m', some w) ∧
      ((rs = [] ∧ w = .null ∧ m' = m) ∨
       (∃ q ∈ rs, w = .ptr q ∧ (∀ r ∈ rs, t.kf m q ≤ t.kf m r) ∧ t.Rep m' o (rs.erase q) ∧ t.Ready m' q ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧ (m.Fresh → m'.Fresh))) := by
  obtain ⟨loc0, hfr, hpar, hr0⟩ := t.rf_frame (m := m) (o := o)
  obtain ⟨w, hcF, hw⟩ := t.first_spec hlkF hown hr (d + 1)
  rcases hw with ⟨rfl, rfl⟩ | ⟨q, hq, rfl, hmin⟩
  · obtain ⟨m', v, hc, hv0, hm'⟩ := callAt_some (P := fun m' v => v = .null ∧ m' = m) hlk hfr t.removeFirst_body (by
      simp only [removeFirstSS]
      refine ex_call_to (by rw [hr0]; rfl) (args_nil hpar) hcF ?_
      have h1 : (loc0.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hr0]; rfl
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h1) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, rfl⟩)
    exact ⟨m', .null, by rw [hv0] at hc; exact hc, Or.inl ⟨rfl, rfl, hm'⟩⟩
  · obtain ⟨m1, hcR, hr1, hrdy, -, hpw, -, -, hf⟩ := t.remove_spec hv hlkR hlkU hlkD hown hr hq d
    obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some (P := fun m' v => v = .ptr q ∧ (t.Rep m' o (rs.erase q) ∧ t.Ready m' q ∧
        PWrites (t.opW m o (· ∈ rs)) m m' ∧ (m.Fresh → m'.Fresh))) hlk hfr t.removeFirst_body (by
      simp only [removeFirstSS]
      refine ex_call_to (by rw [hr0]; rfl) (args_nil hpar) hcF ?_
      have h1 : (loc0.set "_r" (.ptr q)).get? "_r" = some (.ptr q) := by rw [Env.get?_set_self, hr0]; rfl
      have hp1 : t.c.glob = none → (loc0.set "_r" (.ptr q)).get? "parent" = some (.ptr o) := fun h => by
        rw [Env.get?_set_ne _ (by decide)]; exact hpar h
      refine ex_when (β := true) (ev_bin_ok (by decide) (by decide) (ev_var h1) rfl rfl) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_call (args_lit' hp1 (rv "_r") (ev_var h1)) hcR ?_
      exact ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, hr1, hrdy, hpw, hf⟩)
    exact ⟨m', .ptr q, hc, Or.inr ⟨q, hq, rfl, hmin, hP⟩⟩

end Bh

end Amcc.Gen.BheapC
