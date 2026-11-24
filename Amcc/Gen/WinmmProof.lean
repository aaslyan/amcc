import Amcc.Gen.Winmm
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeC

/-!
# `amcc.winmm`: call specifications (card `winmm`)

Proved once for any valid `Winmm.Cfg` (`c`, `mc`, `valfld`, `vt`, `isMax`):

* `WRep cfg m o val qs`: window list `c` holds `qs`, monotonic list `mc` holds
  `mono cfg.isMax val qs`, and every row `q ∈ qs` has `valfld` encoding `val q`.
* `best_spec`: `Best` returns `(mono cfg.isMax val qs).head?`, memory unchanged.
* `pop_spec`: `Pop` returns `qs.head?`, establishes `WRep cfg m' o val qs.tail`,
  and writes only the two lists' footprints.
* `push_spec`: `Push(q)` appends `q` to the window, pops dominated elements from
  the tail of `mc` and appends `q` to `mc`, establishing
  `WRep cfg m' o val (qs ++ [q])`, and writes only the two lists' footprints.
* `wrep_reads`: `WRep` depends only on the two lists' footprints and the rows'
  `valfld` fields (frame law).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Winmm

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.RbtreeC Amcc.Containers

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [Env.get?_set_self, hw]; rfl

/-! ## Validity, values, representation, and footprints -/

/-- All 13 field names used by a `Winmm.Cfg`: owner+row fields of `c`, owner+row
fields of `mc`, and `valfld`. -/
def Cfg.allNames (cfg : Cfg) : List Ident :=
  Llist.ownerNames cfg.c ++ Llist.rowNames cfg.c ++
  Llist.ownerNames cfg.mc ++ Llist.rowNames cfg.mc ++ [cfg.valfld]

/-- Structural validity of a `Winmm.Cfg` (decidable per field). -/
def Cfg.Valid (cfg : Cfg) : Prop :=
  cfg.c.owner = cfg.mc.owner ∧ cfg.c.elem = cfg.mc.elem ∧ cfg.c.glob = cfg.mc.glob ∧
  cfg.vt ≠ .bool ∧ cfg.allNames.Nodup

instance (cfg : Cfg) : Decidable cfg.Valid := by unfold Cfg.Valid; infer_instance

/-- Row `q`'s `valfld` decodes as scalar integer `v` of type `cfg.vt`. -/
def HasVal (cfg : Cfg) (m : Mem) (q : Path) (v : Nat) : Prop :=
  decKey cfg.vt (rdP m q cfg.valfld) = some v

/-- The representation invariant of a sliding-window min/max queue at owner `o`. -/
structure WRep (cfg : Cfg) (m : Mem) (o : Path) (val : Path → Nat) (qs : List Path) : Prop where
  win  : Llist.Rep cfg.c m o qs
  mon  : Llist.Rep cfg.mc m o (mono cfg.isMax val qs)
  vals : ∀ q ∈ qs, HasVal cfg m q (val q)

/-- Paths written by `Push`/`Pop`: the two lists' footprints over `rows`. -/
def wfp (cfg : Cfg) (o : Path) (rows : Path → Prop) : Path → Prop :=
  fun w => Llist.fp cfg.c o rows w ∨ Llist.fp cfg.mc o rows w

/-- Paths read by `WRep`: both lists' footprints plus `valfld` on `rows`. -/
def wfpRead (cfg : Cfg) (o : Path) (rows : Path → Prop) : Path → Prop :=
  fun w => wfp cfg o rows w ∨ ∃ x, rows x ∧ w = fldPath x cfg.valfld

private theorem nodup_disj_append {α : Type} {l1 l2 : List α} (h : (l1 ++ l2).Nodup) :
    ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => (List.nodup_append.mp h).2.2 x hx1 x hx2 rfl

private theorem llist_fp_disj_other {c1 c2 : FieldCtx} {o : Path} {S1 S2 : Path → Prop}
    (h1 : ∀ f ∈ Llist.ownerNames c1, f ∉ Llist.ownerNames c2 ∧ f ∉ Llist.rowNames c2)
    (h2 : ∀ f ∈ Llist.rowNames c1, f ∉ Llist.ownerNames c2 ∧ f ∉ Llist.rowNames c2)
    (hsep : Llist.SepOn o (fun x => S1 x ∨ S2 x)) :
    ∀ w r, Llist.fp c1 o S1 w → Llist.fp c2 o S2 r → w.overlaps r = false := by
  rintro w r (⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩) (⟨g, hg, rfl⟩ | ⟨y, g, hy, hg, rfl⟩)
  · exact fldPath_ne_disjoint (fun he => (h1 f hf).1 (he ▸ hg))
  · by_cases e : o = y
    · subst e; exact fldPath_ne_disjoint (fun he => (h1 f hf).2 (he ▸ hg))
    · exact fldPath_disjoint ((hsep o y (Or.inl rfl) (Or.inr (Or.inr hy))).resolve_left e)
  · by_cases e : x = o
    · subst e; exact fldPath_ne_disjoint (fun he => (h2 f hf).1 (he ▸ hg))
    · exact fldPath_disjoint ((hsep x o (Or.inr (Or.inl hx)) (Or.inl rfl)).resolve_left e)
  · by_cases e : x = y
    · subst e; exact fldPath_ne_disjoint (fun he => (h2 f hf).2 (he ▸ hg))
    · exact fldPath_disjoint ((hsep x y (Or.inr (Or.inl hx)) (Or.inr (Or.inr hy))).resolve_left e)

private theorem fp_disj_valfld {c1 : FieldCtx} {vf : Ident} {o : Path} {S : Path → Prop}
    (h1 : ∀ f ∈ Llist.ownerNames c1, f ≠ vf) (h2 : ∀ f ∈ Llist.rowNames c1, f ≠ vf)
    (hsep : Llist.SepOn o S) {y : Path} (hy : S y) :
    ∀ w, Llist.fp c1 o S w → w.overlaps (fldPath y vf) = false := by
  rintro w (⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · by_cases e : o = y
    · subst e; exact fldPath_ne_disjoint (h1 f hf)
    · exact fldPath_disjoint ((hsep o y (Or.inl rfl) (Or.inr hy)).resolve_left e)
  · by_cases e : x = y
    · subst e; exact fldPath_ne_disjoint (h2 f hf)
    · exact fldPath_disjoint ((hsep x y (Or.inr hx) (Or.inr hy)).resolve_left e)

private theorem rep_readable {c : FieldCtx} {m : Mem} {o : Path} {qs : List Path}
    (hr : Llist.Rep c m o qs) : ∀ r, Llist.fp c o (· ∈ qs) r → (readMem m r).isSome := by
  obtain ⟨_, _, he, _⟩ := hr
  rintro r (⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · simp only [Llist.ownerNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · show (rdP m o (c.pfN "head")).isSome; rw [he.1.1]; rfl
    · show (rdP m o (c.pfN "tail")).isSome; rw [he.1.2.1]; rfl
    · show (rdP m o (c.pfN "n")).isSome; rw [he.1.2.2]; rfl
  · simp only [Llist.rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · show (rdP m x (Llist.nextF c)).isSome; rw [(he.2 x hx).1]; rfl
    · show (rdP m x (Llist.prevF c)).isSome; rw [(he.2 x hx).2.1]; rfl
    · show (rdP m x (Llist.inF c)).isSome; rw [(he.2 x hx).2.2]; rfl

private theorem Cfg.valid_disj {cfg : Cfg} (hv : cfg.Valid) :
    (∀ f ∈ Llist.ownerNames cfg.c, f ∉ Llist.ownerNames cfg.mc ∧ f ∉ Llist.rowNames cfg.mc ∧ f ≠ cfg.valfld) ∧
    (∀ f ∈ Llist.rowNames cfg.c, f ∉ Llist.ownerNames cfg.mc ∧ f ∉ Llist.rowNames cfg.mc ∧ f ≠ cfg.valfld) ∧
    (∀ f ∈ Llist.ownerNames cfg.mc, f ∉ Llist.ownerNames cfg.c ∧ f ∉ Llist.rowNames cfg.c ∧ f ≠ cfg.valfld) ∧
    (∀ f ∈ Llist.rowNames cfg.mc, f ∉ Llist.ownerNames cfg.c ∧ f ∉ Llist.rowNames cfg.c ∧ f ≠ cfg.valfld) := by
  have hnd := hv.2.2.2.2
  unfold Cfg.allNames at hnd
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hnd
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_append.mp h1.2.1
  have h3 := List.nodup_append.mp h2.2.1
  have h4 := List.nodup_append.mp h3.2.1
  refine ⟨fun f hf => ⟨fun h => h1.2.2 f hf f (by simp [h]) rfl,
                      fun h => h1.2.2 f hf f (by simp [h]) rfl,
                      fun h => h1.2.2 f hf f (by simp [h]) rfl⟩,
          fun f hf => ⟨fun h => h2.2.2 f hf f (by simp [h]) rfl,
                      fun h => h2.2.2 f hf f (by simp [h]) rfl,
                      fun h => h2.2.2 f hf f (by simp [h]) rfl⟩,
          fun f hf => ⟨fun h => h1.2.2 f h f (by simp [hf]) rfl,
                      fun h => h2.2.2 f h f (by simp [hf]) rfl,
                      fun h => h3.2.2 f hf f (by simp [h]) rfl⟩,
          fun f hf => ⟨fun h => h1.2.2 f h f (by simp [hf]) rfl,
                      fun h => h2.2.2 f h f (by simp [hf]) rfl,
                      fun h => h4.2.2 f hf f (by simp [h]) rfl⟩⟩

private theorem Cfg.args_eq {cfg : Cfg} (hv : cfg.Valid) {o : Path} :
    argsV cfg.mc o = argsV cfg.c o := by
  unfold argsV; rw [← hv.2.2.1]

private theorem Cfg.ownerAt_mc {cfg : Cfg} (hv : cfg.Valid) {o : Path} (hown : OwnerAt cfg.c o) :
    OwnerAt cfg.mc o := by
  unfold OwnerAt at hown ⊢; rw [← hv.2.2.1]; exact hown

private theorem Cfg.mc_args_eval {cfg : Cfg} (hv : cfg.Valid) {m : Mem} {loc : Env} {o : Path}
    (hpar : cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) :
    cfg.mc.args.mapM (evalExpr (m.toStore loc)) = .ok (argsV cfg.mc o) :=
  Llist.args_own (fun h => hpar (hv.2.2.1.trans h))

private theorem Cfg.mc_args_row_eval {cfg : Cfg} (hv : cfg.Valid) {m : Mem} {loc : Env} {o q : Path}
    {x : Ident} (hpar : cfg.c.glob = none → loc.get? "parent" = some (.ptr o))
    (hx : loc.get? x = some (.ptr q)) :
    (cfg.mc.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV cfg.mc o ++ [.ptr q]) := by
  unfold FieldCtx.args argsV
  cases hc : cfg.mc.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar (hv.2.2.1.trans hc))) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hx) rfl

private theorem Cfg.c_args_row_eval {cfg : Cfg} {m : Mem} {loc : Env} {o q : Path}
    {x : Ident} (hpar : cfg.c.glob = none → loc.get? "parent" = some (.ptr o))
    (hx : loc.get? x = some (.ptr q)) :
    (cfg.c.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV cfg.c o ++ [.ptr q]) := by
  unfold FieldCtx.args argsV
  cases hc : cfg.c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hx) rfl

private theorem hasVal_read {cfg : Cfg} {m : Mem} {q : Path} {v : Nat}
    (h : HasVal cfg m q v) :
    ∃ w, rdP m q cfg.valfld = some w ∧ decKey cfg.vt (some w) = some v := by
  unfold HasVal at h
  cases hrd : rdP m q cfg.valfld with
  | none => rw [hrd] at h; cases hvt : cfg.vt <;> simp [decKey, hvt] at h
  | some w => exact ⟨w, rfl, hrd ▸ h⟩

private theorem eval_le_decKey {vt : ScalarTy} (hvt : vt ≠ .bool) {va vb : Value} {a b : Nat}
    (ha : decKey vt (some va) = some a) (hb : decKey vt (some vb) = some b) :
    evalBin .le va vb = .ok (.bool (decide (a ≤ b))) := by
  cases vt with
  | bool => exact absurd rfl hvt
  | u8 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt8.le_iff_toNat_le]
  | u32 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt32.le_iff_toNat_le]
  | u64 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt64.le_iff_toNat_le]

/-- **Frame law for `WRep`**: `WRep` depends only on the two lists' footprints and the rows'
`valfld` fields. -/
theorem wrep_reads (cfg : Cfg) (o : Path) (val : Path → Nat) (qs : List Path) :
    PReads (wfpRead cfg o (· ∈ qs)) (fun m => WRep cfg m o val qs) := by
  intro m m' hag hr
  refine ⟨Llist.rep_reads o qs m m' (fun w hw => hag w (Or.inl (Or.inl hw))) hr.win,
          Llist.rep_reads o (mono cfg.isMax val qs) m m'
            (fun w hw => hag w (Or.inl (Or.inr (Llist.fp_mono (fun _ hx => mono_mem hx) w hw)))) hr.mon,
          fun q hq => ?_⟩
  have h1 := hr.vals q hq
  unfold HasVal at h1 ⊢
  rw [show rdP m' q cfg.valfld = readMem m' (fldPath q cfg.valfld) from rfl,
      hag (fldPath q cfg.valfld) (Or.inr ⟨q, hq, rfl⟩)]
  exact h1

/-! ## `Best` -/

/-- **`Best()`**: returns the head of `mc` (`(mono cfg.isMax val qs).head?`), memory unchanged. -/
theorem best_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Best") = .ok (bestDef cfg))
    (hlkF : lookupFun p (cfg.mc.fn "First") = .ok (Llist.firstDef cfg.mc))
    {m : Mem} {o : Path} {val : Path → Nat} {qs : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o val qs) (d : Nat) :
    callAt p (d + 1) m (cfg.c.fn "Best") (argsV cfg.c o) =
      .ok (m, some (Llist.encP (mono cfg.isMax val qs).head?)) := by
  have hownM := cfg.ownerAt_mc hv hown
  have hfr : ∃ loc, buildFrame m (bestDef cfg) (argsV cfg.c o) = .ok loc ∧
      (cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧ (loc.get? "_r").isSome := by
    unfold OwnerAt at hown
    unfold argsV
    cases hc : cfg.c.glob with
    | none =>
      refine ⟨[("parent", .ptr o), ("_r", .null)], ?_, fun _ => rfl, rfl⟩
      simp [buildFrame, bindParams, bestDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, hc, hv.2.2.1.symm, stmtMentions, lvalMentions, exprMentions, blk, callTo, ret,
        rv, ptrL, nul, Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure, evalExpr]
    | some g =>
      refine ⟨[("_r", .null)], ?_, (fun h => by cases h), rfl⟩
      simp [buildFrame, bindParams, bestDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, hc, hv.2.2.1.symm, stmtMentions, lvalMentions, exprMentions, blk, callTo, ret,
        rv, ptrL, nul, Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure, evalExpr]
  obtain ⟨loc, hfr, hpar, hr0⟩ := hfr
  have hbody : (bestDef cfg).body = Stmt.block
      [callTo "_r" (cfg.mc.fn "First") cfg.mc.args, ret (rv "_r")] := rfl
  refine callAt_val hlk hfr hbody ?_
  have hF := Llist.rep_first hlkF hownM hr.mon d
  refine ex_call_to hr0 (cfg.mc_args_eval hv hpar) hF ?_
  exact ex_ret (x_ret_some (ev_var (gss hr0))) ⟨rfl, rfl⟩

/-! ## `Pop` -/

/-- **`Pop()`**: removes and returns the head of `c` (or `NULL`), keeping `WRep` on `qs.tail`,
and writing only the two lists' footprints. -/
theorem pop_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Pop") = .ok (popDef cfg))
    (hlkFC : lookupFun p (cfg.c.fn "First") = .ok (Llist.firstDef cfg.c))
    (hlkFM : lookupFun p (cfg.mc.fn "First") = .ok (Llist.firstDef cfg.mc))
    (hlkRC : lookupFun p (cfg.c.fn "Remove") = .ok (Llist.removeDef cfg.c))
    (hlkRFC : lookupFun p (cfg.c.fn "RemoveFirst") = .ok (Llist.removeFirstDef cfg.c))
    (hlkRM : lookupFun p (cfg.mc.fn "Remove") = .ok (Llist.removeDef cfg.mc))
    (hlkRFM : lookupFun p (cfg.mc.fn "RemoveFirst") = .ok (Llist.removeFirstDef cfg.mc))
    {m : Mem} {o : Path} {val : Path → Nat} {qs : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o val qs) (d : Nat) :
    ∃ m', callAt p (d + 2) m (cfg.c.fn "Pop") (argsV cfg.c o) = .ok (m', some (Llist.encP qs.head?)) ∧
      WRep cfg m' o val qs.tail ∧ PWrites (wfp cfg o (· ∈ qs)) m m' := by
  have hownM := cfg.ownerAt_mc hv hown
  have hdisj := cfg.valid_disj hv
  have hfr : ∃ loc, buildFrame m (popDef cfg) (argsV cfg.c o) = .ok loc ∧
      (cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      (loc.get? "_r").isSome ∧ (loc.get? "_h").isSome := by
    unfold OwnerAt at hown
    unfold argsV
    cases hc : cfg.c.glob with
    | none =>
      refine ⟨[("parent", .ptr o), ("_r", .null), ("_h", .null)], ?_, fun _ => rfl, rfl, rfl⟩
      simp [buildFrame, bindParams, popDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, hc, hv.2.2.1.symm, stmtMentions, lvalMentions, exprMentions, blk, callTo, call,
        when, notNull, eq, ne, ret, rv, ptrL, nul, Stmt.block, Stmt.when, List.foldlM, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
    | some g =>
      refine ⟨[("_r", .null), ("_h", .null)], ?_, (fun h => by cases h), rfl, rfl⟩
      simp [buildFrame, bindParams, popDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, hc, hv.2.2.1.symm, stmtMentions, lvalMentions, exprMentions, blk, callTo, call,
        when, notNull, eq, ne, ret, rv, ptrL, nul, Stmt.block, Stmt.when, List.foldlM, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
  obtain ⟨loc, hfr, hpar, hr0, hh0⟩ := hfr
  have hbody : (popDef cfg).body = Stmt.block
      [ callTo "_r" (cfg.c.fn "First") cfg.c.args
      , when (notNull "_r" cfg.c.elem)
          [ callTo "_h" (cfg.mc.fn "First") cfg.mc.args
          , when (eq (rv "_h") (rv "_r")) [call (cfg.mc.fn "RemoveFirst") cfg.mc.args]
          , call (cfg.c.fn "RemoveFirst") cfg.c.args ]
      , ret (rv "_r") ] := rfl
  obtain ⟨_, hcW, _, hsepW⟩ := hr.win
  have hmtail := mono_tail cfg.isMax val hcW.nodup
  obtain ⟨m', _, hcall, rfl, hW', hw'⟩ :=
    callAt_some (P := fun m' v => v = Llist.encP qs.head? ∧ WRep cfg m' o val qs.tail ∧
      PWrites (wfp cfg o (· ∈ qs)) m m') hlk hfr hbody (by
      have hFC := Llist.rep_first hlkFC hown hr.win (d + 1)
      refine ex_call_to hr0 (Llist.args_own hpar) hFC ?_
      let l1 := loc.set "_r" (Llist.encP qs.head?)
      have h1p : cfg.c.glob = none → l1.get? "parent" = some (.ptr o) := fun h => by
        simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar h
      have h1r : l1.get? "_r" = some (Llist.encP qs.head?) := gss hr0
      have h1h : (l1.get? "_h").isSome := get?_set_isSome hh0
      change Ex p (cl p (d + 2)) _ (m.toStore l1) _
      cases hq : qs with
      | nil =>
        rw [hq] at h1r hmtail hr
        simp only [List.head?_nil] at h1r
        have hnn0 : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool false) := by
          simp only [notNull, rv, nul, ne]; rw [ev_ne_null h1r]; rfl
        refine ex_when hnn0 ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        exact ex_ret (x_ret_some (ev_var h1r)) ⟨Llist.encP none, rfl, by simp [hq, Llist.encP],
          by simp only [hq, List.tail_nil]; exact hr, PWrites.refl _ m⟩
      | cons q rest =>
        rw [hq] at h1r hmtail hr hsepW
        simp only [List.head?_cons] at h1r
        have hnn1 : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool true) := by
          simp only [notNull, rv, nul, ne]; rw [ev_ne_null h1r]; rfl
        refine ex_when hnn1 ?_
        simp only [if_true, List.cons_append, List.nil_append]
        have hFM := Llist.rep_first hlkFM hownM hr.mon (d + 1)
        refine ex_call_to h1h (cfg.mc_args_eval hv h1p) hFM ?_
        let l2 := l1.set "_h" (Llist.encP (mono cfg.isMax val (q :: rest)).head?)
        have h2p : cfg.c.glob = none → l2.get? "parent" = some (.ptr o) := fun h => by
          simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p h
        have h2r : l2.get? "_r" = some (.ptr q) := by
          simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1r
        have h2h : l2.get? "_h" = some (Llist.encP (mono cfg.isMax val (q :: rest)).head?) := gss h1h
        have heq_ev : evalExpr (m.toStore l2) (eq (rv "_h") (rv "_r")) =
            .ok (.bool (decide ((mono cfg.isMax val (q :: rest)).head? = some q))) := by
          cases hm : (mono cfg.isMax val (q :: rest)).head? with
          | none =>
            rw [hm] at h2h
            exact (ev_bin_ok (by decide) (by decide) (ev_var h2h) (ev_var h2r) rfl).trans (by simp [Llist.encP])
          | some h =>
            rw [hm] at h2h
            exact (ev_bin_ok (by decide) (by decide) (ev_var h2h) (ev_var h2r) rfl).trans
              (by congr 2; exact Bool.eq_iff_iff.mpr (by simp))
        have keepC : ∀ m1 m2, PWrites (Llist.fp cfg.mc o (· ∈ q :: rest)) m1 m2 →
            Llist.Rep cfg.c m1 o (q :: rest) → Llist.Rep cfg.c m2 o (q :: rest) := fun m1 m2 hw hrc =>
          Llist.rep_reads o (q :: rest) m1 m2 (fun r hrf => hw.2 r (fun w hww =>
            llist_fp_disj_other (fun f hf => ⟨(hdisj.2.2.1 f hf).1, (hdisj.2.2.1 f hf).2.1⟩)
              (fun f hf => ⟨(hdisj.2.2.2 f hf).1, (hdisj.2.2.2 f hf).2.1⟩)
              (hsepW.mono (fun x hx => hx.elim id id)) w r hww hrf) (rep_readable hrc r hrf)) hrc
        have keepM : ∀ m1 m2 ms, (∀ x ∈ ms, x ∈ q :: rest) →
            PWrites (Llist.fp cfg.c o (· ∈ q :: rest)) m1 m2 →
            Llist.Rep cfg.mc m1 o ms → Llist.Rep cfg.mc m2 o ms := fun m1 m2 ms hsub hw hrm =>
          Llist.rep_reads o ms m1 m2 (fun r hrf => hw.2 r (fun w hww =>
            llist_fp_disj_other (fun f hf => ⟨(hdisj.1 f hf).1, (hdisj.1 f hf).2.1⟩)
              (fun f hf => ⟨(hdisj.2.1 f hf).1, (hdisj.2.1 f hf).2.1⟩)
              (hsepW.mono (fun x hx => hx.elim id (hsub x))) w r hww hrf) (rep_readable hrm r hrf)) hrm
        have keepVals : ∀ m1 m2, PWrites (wfp cfg o (· ∈ q :: rest)) m1 m2 →
            (∀ x ∈ rest, HasVal cfg m1 x (val x)) → (∀ x ∈ rest, HasVal cfg m2 x (val x)) := fun m1 m2 hw hvs x hx => by
          have hxm : x ∈ q :: rest := List.mem_cons_of_mem _ hx
          obtain ⟨w0, hw0, _⟩ := hasVal_read (hvs x hx)
          have h1 := hvs x hx
          unfold HasVal at h1 ⊢
          rw [show rdP m2 x cfg.valfld = readMem m2 (fldPath x cfg.valfld) from rfl,
              hw.2 (fldPath x cfg.valfld) (fun w hww => by
                rcases hww with hww | hww
                · exact fp_disj_valfld (fun f hf => (hdisj.1 f hf).2.2) (fun f hf => (hdisj.2.1 f hf).2.2) hsepW hxm w hww
                · exact fp_disj_valfld (fun f hf => (hdisj.2.2.1 f hf).2.2) (fun f hf => (hdisj.2.2.2 f hf).2.2) hsepW hxm w hww)
                (by show (rdP m1 x cfg.valfld).isSome; rw [hw0]; rfl)]
          exact h1
        by_cases hhm : (mono cfg.isMax val (q :: rest)).head? = some q
        · rw [decide_eq_true hhm] at heq_ev
          refine ex_when heq_ev ?_
          simp only [if_true, List.cons_append, List.nil_append]
          obtain ⟨m1, hcRFM, hrM1, hwM1, -⟩ := Llist.rep_removeFirst (Llist.valid cfg.mc) hlkRM hlkRFM hownM hr.mon d
          have hwM1' : PWrites (Llist.fp cfg.mc o (· ∈ q :: rest)) m m1 :=
            hwM1.mono (Llist.fp_mono (fun _ hx => mono_mem hx))
          have hrW1 : Llist.Rep cfg.c m1 o (q :: rest) := keepC m m1 hwM1' hr.win
          obtain ⟨m2, hcRFC, hrW2, hwW2, -⟩ := Llist.rep_removeFirst (Llist.valid cfg.c) hlkRC hlkRFC hown hrW1 d
          have hmono_eq : mono cfg.isMax val rest = (mono cfg.isMax val (q :: rest)).tail := by
            simpa [hhm] using hmtail
          have hrM2 : Llist.Rep cfg.mc m2 o (mono cfg.isMax val rest) :=
            hmono_eq ▸ keepM m1 m2 _ (fun x hx => mono_mem (List.mem_of_mem_tail hx)) hwW2 hrM1
          have hwAll : PWrites (wfp cfg o (· ∈ q :: rest)) m m2 :=
            (hwM1'.mono (fun _ h => Or.inr h)).trans (hwW2.mono (fun _ h => Or.inl h))
          refine ex_call (cfg.mc_args_eval hv h2p) hcRFM ?_
          refine ex_call (Llist.args_own h2p) hcRFC ?_
          exact ex_ret (x_ret_some (ev_var h2r)) ⟨.ptr q, rfl, by simp [hq, Llist.encP],
            by simp only [hq, List.tail_cons]; exact ⟨hrW2, hrM2, keepVals m m2 hwAll (fun x hx => hr.vals x (List.mem_cons_of_mem _ hx))⟩,
            by simpa [hq] using hwAll⟩
        · rw [decide_eq_false hhm] at heq_ev
          refine ex_when heq_ev ?_
          simp only [Bool.false_eq_true, if_false, List.nil_append]
          obtain ⟨m2, hcRFC, hrW2, hwW2, -⟩ := Llist.rep_removeFirst (Llist.valid cfg.c) hlkRC hlkRFC hown hr.win d
          have hmono_eq : mono cfg.isMax val rest = mono cfg.isMax val (q :: rest) := by
            simpa [hhm] using hmtail
          have hrM2 : Llist.Rep cfg.mc m2 o (mono cfg.isMax val rest) :=
            hmono_eq ▸ keepM m m2 _ (fun x hx => mono_mem hx) hwW2 hr.mon
          have hwAll : PWrites (wfp cfg o (· ∈ q :: rest)) m m2 := hwW2.mono (fun _ h => Or.inl h)
          refine ex_call (Llist.args_own h2p) hcRFC ?_
          exact ex_ret (x_ret_some (ev_var h2r)) ⟨.ptr q, rfl, by simp [hq, Llist.encP],
            by simp only [hq, List.tail_cons]; exact ⟨hrW2, hrM2, keepVals m m2 hwAll (fun x hx => hr.vals x (List.mem_cons_of_mem _ hx))⟩,
            by simpa [hq] using hwAll⟩)
  exact ⟨m', hcall, hW', hw'⟩

/-! ## `Push` -/

private theorem dropLast_append_one {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => simp [List.dropLast, ih]

private theorem prevB_mem_aux {α : Type} [DecidableEq α] :
    ∀ (p : Option α) (xs : List α) (q x : α),
      prevB p xs q = some x → p = some x ∨ x ∈ xs
  | _, [], _, _, h => by cases h
  | p, a :: rest, q, x, h => by
    simp only [prevB] at h
    by_cases he : a = q
    · rw [if_pos he] at h; exact Or.inl h
    · rw [if_neg he] at h
      rcases prevB_mem_aux (some a) rest q x h with h1 | h2
      · cases h1; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem prevB_mem {α : Type} [DecidableEq α] {xs : List α} {q x : α}
    (h : prevB none xs q = some x) : x ∈ xs :=
  (prevB_mem_aux none xs q x h).resolve_left (by simp)

private theorem erase_getLast_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {x : α}, xs.Nodup → xs.getLast? = some x → xs.erase x = xs.dropLast
  | [], _, _, h => by cases h
  | [a], x, _, h => by simp at h; subst h; simp
  | a :: b :: rest, x, hnd, h => by
    have hlast : (b :: rest).getLast? = some x := by simpa using h
    have hmem : x ∈ b :: rest := List.mem_of_getLast? hlast
    have hne : a ≠ x := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hmem)
    have hb : (a == x) = false := beq_eq_false_iff_ne.mpr hne
    rw [List.erase_cons, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    congr 1
    exact erase_getLast_of_nodup (List.nodup_cons.mp hnd).2 hlast

private theorem take_sub_one_eq_dropLast {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    (xs.take (xs.length - k)).dropLast = xs.take (xs.length - (k + 1)) := by
  have h1 : xs.length - k = (xs.length - (k + 1)) + 1 := by omega
  rw [h1, List.take_add_one]
  have hlt : xs.length - (k + 1) < xs.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  exact dropLast_append_one (xs.take (xs.length - (k + 1))) xs[xs.length - (k + 1)]

/-- **`Push(q)`**: appends `q` to the window `c`, removes all dominated rows from the tail of `mc`
and appends `q` to `mc`, establishing `WRep cfg m' o val (qs ++ [q])`, and writes only the two
lists' footprints over `q :: qs`. -/
theorem push_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Push") = .ok (pushDef cfg))
    (hlkIC : lookupFun p (cfg.c.fn "Insert") = .ok (Llist.insertDef cfg.c))
    (hlkLM : lookupFun p (cfg.mc.fn "Last") = .ok (Llist.lastDef cfg.mc))
    (hlkRM : lookupFun p (cfg.mc.fn "Remove") = .ok (Llist.removeDef cfg.mc))
    (hlkIM : lookupFun p (cfg.mc.fn "Insert") = .ok (Llist.insertDef cfg.mc))
    {m : Mem} {o q : Path} {val : Path → Nat} {qs : List Path}
    {kc km : Llist.Link Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o val qs)
    (hq : q ∉ qs) (hkc : Llist.EncE cfg.c m q kc) (hkcf : kc.inl = false)
    (hkm : Llist.EncE cfg.mc m q km) (hkmf : km.inl = false)
    (hqv : HasVal cfg m q (val q))
    (hsep : Llist.SepOn o (· ∈ q :: qs))
    (hlen : (mono cfg.isMax val qs).length < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 1) m (cfg.c.fn "Push") (argsV cfg.c o ++ [.ptr q]) = .ok (m', none) ∧
      WRep cfg m' o val (qs ++ [q]) ∧ PWrites (wfp cfg o (· ∈ q :: qs)) m m' := by
  have hownM := cfg.ownerAt_mc hv hown
  have hdisj := cfg.valid_disj hv
  obtain ⟨sM, hcM, heM, -⟩ := hr.mon
  have hglobM : ∀ g, cfg.c.glob = some g → ∃ v, Env.get? m.glb g = some v := fun g hg =>
    heM.glob hownM g (hv.2.2.1.symm.trans hg)
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown hglobM (op := "Push")
    (ps := [("row", cfg.c.eT)]) (r := none) (ls := [u32L "_k", u32L "_i", ptrL "_t" cfg.c.elem])
    (body := [ call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
             , set (lv "_k") (cfg.mc.rpf "n")
             , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args
             , loopW "_i" (.var "_k") (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax))
                 [ call (cfg.mc.fn "Remove") (cfg.mc.args ++ [rv "_t"])
                 , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args ]
             , call (cfg.mc.fn "Insert") (cfg.mc.args ++ [rv "row"]) ])
    (by simp [stmtMentions, lvalMentions, exprMentions, blk, set, lv, FieldCtx.rpf, FieldCtx.pf, fx, Stmt.block]) (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV cfg.c o [("row", cfg.c.eT)] [.ptr q]
    [u32L "_k", u32L "_i", ptrL "_t" cfg.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hk0 : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have ht0 : (loc.get? "_t").isSome := by rw [← hloc]; frame_get hown
  have hbody : (pushDef cfg).body = Stmt.block
      [ call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
      , set (lv "_k") (cfg.mc.rpf "n")
      , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args
      , loopW "_i" (.var "_k") (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax))
          [ call (cfg.mc.fn "Remove") (cfg.mc.args ++ [rv "_t"])
          , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args ]
      , call (cfg.mc.fn "Insert") (cfg.mc.args ++ [rv "row"]) ] := rfl
  -- Helper lemmas for frame preservation across `c` and `mc` writes.
  have keepM_of_C : ∀ m1 m2, PWrites (Llist.fp cfg.c o (· ∈ q :: qs)) m1 m2 →
      Llist.Rep cfg.mc m1 o (mono cfg.isMax val qs) →
      Llist.Rep cfg.mc m2 o (mono cfg.isMax val qs) := fun m1 m2 hw hrm =>
    Llist.rep_reads o _ m1 m2 (fun r hrf => hw.2 r (fun w hww =>
      llist_fp_disj_other (fun f hf => ⟨(hdisj.1 f hf).1, (hdisj.1 f hf).2.1⟩)
        (fun f hf => ⟨(hdisj.2.1 f hf).1, (hdisj.2.1 f hf).2.1⟩)
        (hsep.mono (fun x hx => hx.elim id (fun hm => List.mem_cons_of_mem _ (mono_mem hm))))
        w r hww hrf) (rep_readable hrm r hrf)) hrm
  have keepC_of_M : ∀ m1 m2, PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) m1 m2 →
      Llist.Rep cfg.c m1 o (qs ++ [q]) → Llist.Rep cfg.c m2 o (qs ++ [q]) := fun m1 m2 hw hrc =>
    Llist.rep_reads o _ m1 m2 (fun r hrf => hw.2 r (fun w hww =>
      llist_fp_disj_other (fun f hf => ⟨(hdisj.2.2.1 f hf).1, (hdisj.2.2.1 f hf).2.1⟩)
        (fun f hf => ⟨(hdisj.2.2.2 f hf).1, (hdisj.2.2.2 f hf).2.1⟩)
        (hsep.mono (fun x hx => hx.elim id (fun hm => by
          rcases List.mem_append.mp hm with h1 | h1
          · exact List.mem_cons_of_mem _ h1
          · simp at h1; subst h1; exact List.mem_cons_self)))
        w r hww hrf) (rep_readable hrc r hrf)) hrc
  have keepEncM_of_C : ∀ m1 m2, PWrites (Llist.fp cfg.c o (· ∈ q :: qs)) m1 m2 →
      Llist.EncE cfg.mc m1 q km → Llist.EncE cfg.mc m2 q km := fun m1 m2 hw he => by
    have keepF : ∀ f ∈ Llist.rowNames cfg.mc, ∀ v, rdP m1 q f = some v → rdP m2 q f = some v := fun f hf v hrv => by
      show readMem m2 (fldPath q f) = some v
      rw [hw.2 (fldPath q f) (fun w hww =>
        llist_fp_disj_other (fun g hg => ⟨(hdisj.1 g hg).1, (hdisj.1 g hg).2.1⟩)
          (fun g hg => ⟨(hdisj.2.1 g hg).1, (hdisj.2.1 g hg).2.1⟩)
          (hsep.mono (fun x hx => hx.elim id (fun e => by subst e; exact List.mem_cons_self)))
          w (fldPath q f) hww (Llist.fp_row rfl hf)) (by show (rdP m1 q f).isSome; rw [hrv]; rfl)]
      exact hrv
    exact ⟨keepF _ (by simp [Llist.rowNames]) _ he.1,
           keepF _ (by simp [Llist.rowNames]) _ he.2.1,
           keepF _ (by simp [Llist.rowNames]) _ he.2.2⟩
  have keepVals : ∀ m1 m2, PWrites (wfp cfg o (· ∈ q :: qs)) m1 m2 →
      (∀ x ∈ q :: qs, HasVal cfg m1 x (val x)) → (∀ x ∈ q :: qs, HasVal cfg m2 x (val x)) := fun m1 m2 hw hvs x hx => by
    obtain ⟨w0, hw0, _⟩ := hasVal_read (hvs x hx)
    have h1 := hvs x hx
    unfold HasVal at h1 ⊢
    rw [show rdP m2 x cfg.valfld = readMem m2 (fldPath x cfg.valfld) from rfl,
        hw.2 (fldPath x cfg.valfld) (fun w hww => by
          rcases hww with hww | hww
          · exact fp_disj_valfld (fun f hf => (hdisj.1 f hf).2.2) (fun f hf => (hdisj.2.1 f hf).2.2) hsep hx w hww
          · exact fp_disj_valfld (fun f hf => (hdisj.2.2.1 f hf).2.2) (fun f hf => (hdisj.2.2.2 f hf).2.2) hsep hx w hww)
          (by show (rdP m1 x cfg.valfld).isSome; rw [hw0]; rfl)]
    exact h1
  have hvals0 : ∀ x ∈ q :: qs, HasVal cfg m x (val x) := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact hqv
    · exact hr.vals x hxm
  -- Step 1: `Insert` into window `c`
  obtain ⟨m1, hcIC, hrW1, hwIC⟩ := Llist.rep_insert (Llist.valid cfg.c) hlkIC hown hr.win hq hkc hkcf hsep d
  have hwIC' : PWrites (Llist.fp cfg.c o (· ∈ q :: qs)) m m1 :=
    hwIC.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_of_getLast? hx)))
  have hrM1 : Llist.Rep cfg.mc m1 o (mono cfg.isMax val qs) := keepM_of_C m m1 hwIC' hr.mon
  have hkm1 : Llist.EncE cfg.mc m1 q km := keepEncM_of_C m m1 hwIC' hkm
  have hvals1 : ∀ x ∈ q :: qs, HasVal cfg m1 x (val x) := keepVals m m1 (hwIC'.mono (fun _ h => Or.inl h)) hvals0
  -- Decompose `mono qs = pref ++ suff` where `suff` is dominated by `q` and `pref` strictly beats `q`
  obtain ⟨pref, suff, hms_eq, hms_next, hsuff_dom, hpref_beat⟩ := mono_append_suffix cfg.isMax val qs q
  let ms := mono cfg.isMax val qs
  have hms_len : ms.length = pref.length + suff.length := by
    show (mono cfg.isMax val qs).length = pref.length + suff.length
    rw [hms_eq, List.length_append]
  have hnk : (UInt32.ofNat ms.length).toNat = ms.length :=
    UInt32.toNat_ofNat_of_lt' (by change ms.length < 2 ^ 32; exact hlen)
  have ⟨_, hcM1, heM1, _⟩ := hrM1
  have hnM1 : rdP m1 o (cfg.mc.pfN "n") = some (.u32 (UInt32.ofNat ms.length)) := by
    rw [heM1.1.2.2, ← Llist.vlens_par, hcM1.count]
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat ms.length))
  let l2 := l1.set "_t" (Llist.encP ms.getLast?)
  have h2p : l2.get? "parent" = some (.ptr o) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
  have h2row : l2.get? "row" = some (.ptr q) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
  have h2k : l2.get? "_k" = some (.u32 (UInt32.ofNat ms.length)) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide)]; exact gss hk0
  have h2t : l2.get? "_t" = some (Llist.encP ms.getLast?) := gss (get?_set_isSome ht0)
  -- Loop invariant `J i`: after popping `i ≤ suff.length` elements from the tail of `ms`,
  -- `mc` holds `ms.take (ms.length - i)`, `_t` holds its last element, and `q` keeps `km`.
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "row" = some (.ptr q) ∧
    l.get? "_t" = some (Llist.encP (ms.take (ms.length - i)).getLast?) ∧
    Llist.Rep cfg.mc mi o (ms.take (ms.length - i)) ∧
    Llist.EncE cfg.mc mi q km ∧
    PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) m1 mi ∧
    i ≤ suff.length
  let E : CSubset.Store → Prop := fun σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "row" = some (.ptr q) ∧
    Llist.Rep cfg.mc mi o pref ∧
    Llist.EncE cfg.mc mi q km ∧
    PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) m1 mi
  refine callAt_none (P := fun m' => WRep cfg m' o val (qs ++ [q]) ∧
      PWrites (wfp cfg o (· ∈ q :: qs)) m m') hlk hfr hbody ?_
  refine ex_call (cfg.c_args_row_eval (fun _ => hpar) hrow) hcIC ?_
  refine s_var hk0 (ev_pq hpar hnM1) ?_
  have hLM0 := Llist.rep_last hlkLM hownM hrM1 d
  refine ex_call_to (get?_set_isSome ht0) (cfg.mc_args_eval hv (fun _ => by rw [Env.get?_set_ne _ (by decide)]; exact hpar)) hLM0 ?_
  change Ex p (cl p (d + 1)) _ (m1.toStore l2) _
  refine ex_forW_inv (evalIndex_var h2k) J E (fun i σ hi hJ => ?_) (fun σ hJ => ?_)
    ⟨m1, l2, rfl, h2p, h2row, by simpa using h2t, by simpa using hrM1, hkm1, PWrites.refl _ m1, Nat.zero_le _⟩
    (fun σ' hE => ?_)
  · rw [hnk] at hi
    obtain ⟨mi, l, rfl, hlp, hlrow, hlt, hri, hkmi, hwi, his⟩ := hJ
    rw [toStore_setLocal]
    let li := l.set "_i" (.u32 (UInt32.ofNat i))
    have hli : ∀ y, y ≠ "_i" → li.get? y = l.get? y := fun y hy => by simp only [li]; rw [Env.get?_set_ne _ hy]
    have hlp' : li.get? "parent" = some (.ptr o) := by rw [hli _ (by decide)]; exact hlp
    have hlrow' : li.get? "row" = some (.ptr q) := by rw [hli _ (by decide)]; exact hlrow
    have hlt' : li.get? "_t" = some (Llist.encP (ms.take (ms.length - i)).getLast?) := by
      rw [hli _ (by decide)]; exact hlt
    have hvalsi : ∀ x ∈ q :: qs, HasVal cfg mi x (val x) :=
      keepVals m1 mi (hwi.mono (fun _ h => Or.inr h)) hvals1
    by_cases hilt : i < suff.length
    · -- Current tail element is in `suff`, so it is dominated by `q`!
      have hpos : 0 < (ms.take (ms.length - i)).length := by simp; omega
      have hne : ms.take (ms.length - i) ≠ [] := List.ne_nil_of_length_pos hpos
      obtain ⟨t, hlast⟩ : ∃ t, (ms.take (ms.length - i)).getLast? = some t :=
        ⟨(ms.take (ms.length - i)).getLast hne, List.getLast?_eq_some_getLast hne⟩
      have ht_mem_take : t ∈ ms.take (ms.length - i) := List.mem_of_getLast? hlast
      have ht_mem_ms : t ∈ ms := List.mem_of_mem_take ht_mem_take
      have ht_mem_qs : t ∈ qs := mono_mem ht_mem_ms
      -- `t` is specifically in `suff` because `ms.length - i > pref.length`!
      have ht_in_suff : t ∈ suff := by
        have hlen_t : (ms.take (ms.length - i)).length = ms.length - i := by simp
        have hidx0 : (ms.take (ms.length - i))[(ms.take (ms.length - i)).length - 1]? = some t := by
          rw [← List.getLast?_eq_getElem?]; exact hlast
        have hidx : (ms.take (ms.length - i))[ms.length - i - 1]? = some t := by
          rwa [hlen_t] at hidx0
        rw [List.getElem?_take_of_lt (by omega)] at hidx
        have hidx2 : (pref ++ suff)[ms.length - i - 1]? = some t := hms_eq ▸ hidx
        rw [List.getElem?_append_right (by omega)] at hidx2
        exact List.mem_of_getElem? hidx2
      have hdom_t : dom cfg.isMax val t q = true := hsuff_dom t ht_in_suff
      rw [hlast] at hlt'
      obtain ⟨wt, hrt, hdt⟩ := hasVal_read (hvalsi t (List.mem_cons_of_mem _ ht_mem_qs))
      obtain ⟨wq, hrq, hdq⟩ := hasVal_read (hvalsi q List.mem_cons_self)
      have hnn : evalExpr (mi.toStore li) (notNull "_t" cfg.c.elem) = .ok (.bool true) := by
        simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlt']; rfl
      have hdom_ev : evalExpr (mi.toStore li) (domExpr cfg.valfld cfg.isMax) = .ok (.bool true) := by
        unfold domExpr
        rw [dom_iff] at hdom_t
        cases hmx : cfg.isMax
        · rw [hmx] at hdom_t; simp only [Bool.false_eq_true, if_false] at hdom_t ⊢
          refine (ev_bin_ok (by decide) (by decide) (ev_pq hlrow' hrq) (ev_pq hlt' hrt)
            (eval_le_decKey hv.2.2.2.1 hdq hdt)).trans ?_
          simp [hdom_t]
        · rw [hmx] at hdom_t; simp only [if_true] at hdom_t ⊢
          refine (ev_bin_ok (by decide) (by decide) (ev_pq hlt' hrt) (ev_pq hlrow' hrq)
            (eval_le_decKey hv.2.2.2.1 hdt hdq)).trans ?_
          simp [hdom_t]
      have hguard : evalExpr (mi.toStore li) (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax)) =
          .ok (.bool true) := by
        simp only [land, evalExpr, hnn, hdom_ev, bind, Except.bind]
      have ⟨_, hci, _, _⟩ := hri
      obtain ⟨m2, hcRM, hr2, -, hw2⟩ := Llist.rep_remove (Llist.valid cfg.mc) hlkRM hownM hri ht_mem_take d
      have herase : (ms.take (ms.length - i)).erase t = ms.take (ms.length - (i + 1)) := by
        rw [erase_getLast_of_nodup hci.nodup hlast, take_sub_one_eq_dropLast ms i hi]
      rw [herase] at hr2
      have hw2' : PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) mi m2 :=
        hw2.mono (Llist.fp_mono (fun x hx => by
          rcases hx with rfl | hx | hx
          · exact List.mem_cons_of_mem _ ht_mem_qs
          · exact List.mem_cons_of_mem _ (mono_mem (List.mem_of_mem_take (prevB_mem hx)))
          · exact List.mem_cons_of_mem _ (mono_mem (List.mem_of_mem_take (nextAfter_mem hx)))))
      have hkm2 : Llist.EncE cfg.mc m2 q km :=
        Llist.EncE.of_pw (Llist.valid cfg.mc).distinct hw2 (hsep o q (Or.inl rfl) (Or.inr List.mem_cons_self))
          (fun x hx => by
            have hxm : x ∈ qs := by
              rcases hx with rfl | hx | hx
              · exact ht_mem_qs
              · exact mono_mem (List.mem_of_mem_take (prevB_mem hx))
              · exact mono_mem (List.mem_of_mem_take (nextAfter_mem hx))
            exact ⟨hsep x q (Or.inr (List.mem_cons_of_mem _ hxm)) (Or.inr List.mem_cons_self),
                   fun e => hq (e ▸ hxm)⟩) hkmi
      have hLM2 := Llist.rep_last hlkLM hownM hr2 d
      refine Or.inr ⟨hguard, ?_⟩
      refine ex_call (cfg.mc_args_row_eval hv (fun _ => hlp') hlt') hcRM ?_
      refine ex_call_to (by rw [hlt']; rfl) (cfg.mc_args_eval hv (fun _ => hlp')) hLM2 ?_
      refine ex_nil ⟨rfl, m2, _, rfl, ?_, ?_, ?_, hr2, hkm2, hwi.trans hw2', by omega⟩
      · rw [Env.get?_set_ne _ (by decide)]; exact hlp'
      · rw [Env.get?_set_ne _ (by decide)]; exact hlrow'
      · exact gss (by rw [hlt']; rfl)
    · -- `i = suff.length`: remaining prefix is `pref`!
      have hieq : i = suff.length := by omega
      have htake_pref : ms.take (ms.length - i) = pref := by
        rw [hieq, hms_len, Nat.add_sub_cancel]
        show (mono cfg.isMax val qs).take pref.length = pref
        rw [hms_eq, List.take_left]
      rw [htake_pref] at hlt' hri
      cases hlast : pref.getLast? with
      | none =>
        rw [hlast] at hlt'
        have hnn : evalExpr (mi.toStore li) (notNull "_t" cfg.c.elem) = .ok (.bool false) := by
          simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlt']; rfl
        have hguard : evalExpr (mi.toStore li) (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax)) =
            .ok (.bool false) := by
          simp only [land, evalExpr, hnn, bind, Except.bind]
        exact Or.inl ⟨hguard, mi, li, rfl, hlp', hlrow', hri, hkmi, hwi⟩
      | some t =>
        rw [hlast] at hlt'
        have ht_in_pref : t ∈ pref := List.mem_of_getLast? hlast
        have ht_in_qs : t ∈ qs := mono_mem (by rw [hms_eq]; exact List.mem_append_left suff ht_in_pref)
        have hbeat_t : beats cfg.isMax val t q = true := hpref_beat t ht_in_pref
        obtain ⟨wt, hrt, hdt⟩ := hasVal_read (hvalsi t (List.mem_cons_of_mem _ ht_in_qs))
        obtain ⟨wq, hrq, hdq⟩ := hasVal_read (hvalsi q List.mem_cons_self)
        have hnn : evalExpr (mi.toStore li) (notNull "_t" cfg.c.elem) = .ok (.bool true) := by
          simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlt']; rfl
        have hdom_ev : evalExpr (mi.toStore li) (domExpr cfg.valfld cfg.isMax) = .ok (.bool false) := by
          unfold domExpr
          rw [beats_iff] at hbeat_t
          cases hmx : cfg.isMax
          · rw [hmx] at hbeat_t; simp only [Bool.false_eq_true, if_false] at hbeat_t ⊢
            refine (ev_bin_ok (by decide) (by decide) (ev_pq hlrow' hrq) (ev_pq hlt' hrt)
              (eval_le_decKey hv.2.2.2.1 hdq hdt)).trans ?_
            simp; omega
          · rw [hmx] at hbeat_t; simp only [if_true] at hbeat_t ⊢
            refine (ev_bin_ok (by decide) (by decide) (ev_pq hlt' hrt) (ev_pq hlrow' hrq)
              (eval_le_decKey hv.2.2.2.1 hdt hdq)).trans ?_
            simp; omega
        have hguard : evalExpr (mi.toStore li) (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax)) =
            .ok (.bool false) := by
          simp only [land, evalExpr, hnn, hdom_ev, bind, Except.bind]
        exact Or.inl ⟨hguard, mi, li, rfl, hlp', hlrow', hri, hkmi, hwi⟩
  · -- Loop finished at `i = ms.length`: so `suff.length = ms.length` and `pref = []`!
    obtain ⟨mi, l, rfl, hlp, hlrow, -, hri, hkmi, hwi, his⟩ := hJ
    rw [hnk] at hri his
    have hpref0 : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [Nat.sub_self, List.take_zero] at hri
    rw [toStore_setLocal]
    refine ⟨mi, _, rfl, ?_, ?_, hpref0.symm ▸ hri, hkmi, hwi⟩
    · rw [Env.get?_set_ne _ (by decide)]; exact hlp
    · rw [Env.get?_set_ne _ (by decide)]; exact hlrow
  · -- Step 3: `Insert` `q` into `mc`
    obtain ⟨mi, l, rfl, hlp, hlrow, hri, hkmi, hwi⟩ := hE
    have hq_not_pref : q ∉ pref := fun hm => hq (mono_mem (by rw [hms_eq]; exact List.mem_append_left suff hm))
    have hsep_pref : Llist.SepOn o (· ∈ q :: pref) :=
      hsep.mono (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mono_mem (by rw [hms_eq]; exact List.mem_append_left suff hm)))
    obtain ⟨m2, hcIM, hrM2, hwIM⟩ := Llist.rep_insert (Llist.valid cfg.mc) hlkIM hownM hri hq_not_pref hkmi hkmf hsep_pref d
    have hwIM' : PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) mi m2 :=
      hwIM.mono (Llist.fp_mono (fun x hx => by
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mono_mem (by rw [hms_eq]; exact List.mem_append_left suff (List.mem_of_getLast? hx)))))
    have hwM_all : PWrites (Llist.fp cfg.mc o (· ∈ q :: qs)) m1 m2 := hwi.trans hwIM'
    have hwAll : PWrites (wfp cfg o (· ∈ q :: qs)) m m2 :=
      (hwIC'.mono (fun _ h => Or.inl h)).trans (hwM_all.mono (fun _ h => Or.inr h))
    have hrW2 : Llist.Rep cfg.c m2 o (qs ++ [q]) := keepC_of_M m1 m2 hwM_all hrW1
    have hvals2 : ∀ x ∈ qs ++ [q], HasVal cfg m2 x (val x) := fun x hx =>
      keepVals m m2 hwAll hvals0 x (by
        rcases List.mem_append.mp hx with h1 | h1
        · exact List.mem_cons_of_mem _ h1
        · simp at h1; subst h1; exact List.mem_cons_self)
    refine ex_call (cfg.mc_args_row_eval hv (fun _ => hlp) hlrow) hcIM ?_
    exact ex_nil ⟨rfl, ⟨hrW2, hms_next.symm ▸ hrM2, hvals2⟩, hwAll⟩

end Amcc.Gen.Winmm
