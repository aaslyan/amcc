import Lean
import Valloc.Refine.Eval
import Valloc.Refine.Rep

/-!
# `ceval`: symbolic evaluation by goal shape

Looks at the goal (`eval … e = _`, `evalArgs … = _`, `binop … = _`,
`unop … = _`) and applies the one forward lemma for its head, repeatedly.
Arithmetic side goals and value equations are left to the caller.
-/

namespace Valloc.C

/-- Symbolic evaluation (below). -/
syntax "ceval" : tactic
/-- Side goals of symbolic evaluation (below). -/
syntax "cside" : tactic
/-- Evaluate a subgoal to the end (below). -/
syntax "cfinish" : tactic
/-- A word fact in context at an equal address (below). -/
syntax "cword" : tactic

/-- `a && b` with `a` false: `b` is not evaluated. -/
theorem eval_land_false2 {P : Prog} {n : Nat} {st : St} {env : Env} {a b : Exp}
    (ha : ∃ x, eval P n st env a = .ok x ∧ truthy x = .ok false) :
    eval P n st env (.bin .land a b) = .ok (boolVal false) := by
  obtain ⟨x, h1, h2⟩ := ha; exact eval_land_false h1 h2

theorem eval_land_true2 {P : Prog} {n : Nat} {st : St} {env : Env} {a b : Exp} {x y : Val} {r : Bool}
    (ha : eval P n st env a = .ok x ∧ truthy x = .ok true) (hb : eval P n st env b = .ok y)
    (hy : truthy y = .ok r) : eval P n st env (.bin .land a b) = .ok (boolVal r) :=
  eval_land_true ha.1 ha.2 hb hy

theorem eval_cond_true2 {P : Prog} {n : Nat} {st : St} {env : Env} {c a b : Exp} {y : Val}
    (hc : ∃ x, eval P n st env c = .ok x ∧ truthy x = .ok true) (ha : eval P n st env a = .ok y) :
    eval P n st env (.cond c a b) = .ok y := by
  obtain ⟨x, h1, h2⟩ := hc; exact eval_cond_true h1 h2 ha

theorem eval_cond_false2 {P : Prog} {n : Nat} {st : St} {env : Env} {c a b : Exp} {y : Val}
    (hc : ∃ x, eval P n st env c = .ok x ∧ truthy x = .ok false) (hb : eval P n st env b = .ok y) :
    eval P n st env (.cond c a b) = .ok y := by
  obtain ⟨x, h1, h2⟩ := hc; exact eval_cond_false h1 h2 hb

/-- A pointer bound at an earlier state with the same regions. -/
theorem eval_var_here_pt {P : Prog} {n : Nat} {st st₀ : St} {e : Env} {x : String} {loc : Nat → Nat}
    {a : Nat} (h : st₀.regions = st.regions) :
    eval P n st (e.set x (Valloc.Refine.pt st₀ loc a)) (.var x) = .ok (Valloc.Refine.pt st loc a) := by
  rw [Valloc.Refine.pt_congr h]; exact eval_var_here (by simp [Valloc.Refine.pt])

open Lean Elab Tactic Meta

/-- The constructor name at the head of an expression, after unfolding
reducible definitions. -/
def headCtor (e : Expr) : MetaM (Option Name) := do
  let e ← whnf e
  return e.getAppFn.constName?

/-- Prove `p` by `simp [*]` in the current context, or give up. -/
def proveBySimp (p : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar p
  let saved ← saveState
  try
    let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| simp [*])))
    if gs.isEmpty then return some (← instantiateMVars m)
    else
      restoreState saved
      return none
  catch _ =>
    restoreState saved
    return none

/-- The low bits of a model pointer are the low bits of its address. -/
theorem eval_low_pt {P : Prog} {n : Nat} {st st₀ : St} {env : Env} {p m : Exp} {loc : Nat → Nat}
    {a k : Nat} {CR : Region} (hp : eval P n st env p = .ok (Valloc.Refine.pt st₀ loc a))
    (h0 : st₀.regions = st.regions) (hm : eval P n st env m = .ok (.int .w64 k))
    (h1 : st.regions (loc a) = some CR) (h2 : CR.base ≤ a) :
    eval P n st env (.low p m) = .ok (.int .w64 (a &&& k)) := by
  have hb : st₀.baseOf (loc a) = CR.base := by
    simp only [St.baseOf, h0, h1]
  rw [eval_low (r := loc a) (o := a - st₀.baseOf (loc a)) (R := CR) hp hm h1, hb]
  congr 3; omega

theorem eval_low_pt7 {P : Prog} {n : Nat} {st st₀ : St} {env : Env} {p m : Exp} {loc : Nat → Nat}
    {a : Nat} {CR : Region} (hm : eval P n st env m = .ok (.int .w64 7))
    (hp : eval P n st env p = .ok (Valloc.Refine.pt st₀ loc a))
    (h0 : st₀.regions = st.regions) (h1 : st.regions (loc a) = some CR) (h2 : CR.base ≤ a) :
    eval P n st env (.low p m) = .ok (.int .w64 (a % 8)) := by
  rw [eval_low_pt hp h0 hm h1 h2]; congr 2; exact Nat.and_two_pow_sub_one_eq_mod a 3

/-- `apply` a lemma by its global name (it may be declared after this file). -/
def applyNamed (n : Name) : TacticM Unit := do
  let id := mkIdent n
  evalTactic (← `(tactic| apply $id))

/-- Helpers `ceval` executes in place. -/
def inlined : List String :=
  ["tlsf_set_size", "tlsf_set_bits", "tlsf_clear_bits", "tlsf_mark_free", "tlsf_mark_used",
   "tlsf_absorb"]

/-- One step on the main goal; fails if no rule applies. -/
def cevalStep : TacticM Unit := do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, _) := t.eq? | throwError "ceval: not an equation"
  let some f := lhs.getAppFn.constName? | throwError "ceval: no head"
  let run (s : TSyntax `tactic) : TacticM Unit := Term.withoutErrToSorry (evalTactic s)
  if f == ``eval then
    let args := lhs.getAppArgs
    -- expressions built with the notation of `Valloc.C.Alloc`: unfold it first
    if let some d := args[4]!.getAppFn.constName? then
      if (`Valloc.C.Dsl).isPrefixOf d then
        let id := mkIdent d
        run (← `(tactic| simp only [$id:ident]))
        return
    if (← instantiateMVars args[2]!).hasMVar || (← instantiateMVars args[3]!).hasMVar then
      throwError "ceval: state not known yet"
    let e := args[4]!
    let some c ← headCtor e | throwError "ceval: expression not a constructor"
    match c with
    | ``Exp.var =>
      let env ← instantiateMVars args[3]!
      if env.isAppOfArity ``Env.set 3 then
        let .lit (.strVal x) ← whnf (e.getAppArgs[0]!) | throwError "ceval: variable name"
        let .lit (.strVal y) ← whnf (env.getAppArgs[1]!) | throwError "ceval: variable name"
        if x == y then
          run (← `(tactic| first
            | (apply eval_var_here; cside)
            | (apply Valloc.C.eval_var_here_pt)))
        else
          run (← `(tactic| rw [eval_var_there (by decide)]))
      else
        run (← `(tactic| simp only [setDst]))
    | ``Exp.lit => run (← `(tactic| first
        | exact eval_lit64 (by decide) | exact eval_lit32 (by decide) | exact eval_lit))
    | ``Exp.named => run (← `(tactic| first
        | exact eval_named64 (by decide) | exact eval_named32 (by decide) | exact eval_named))
    | ``Exp.null => run (← `(tactic| exact eval_null))
    | ``Exp.bin =>
      let some op ← headCtor (e.getAppArgs[0]!) | throwError "ceval: op"
      if op == ``BinOp.land then
        -- evaluate the left operand to the end, then pick the branch
        run (← `(tactic| first
          | (focus (apply eval_land_false2; apply Exists.intro; constructor; cfinish))
          | (apply eval_land_true2; focus (constructor; cfinish))))
        return
      if op == ``BinOp.lor then throwError "ceval: short-circuit op"
      run (← `(tactic| apply eval_bin (by decide)))
    | ``Exp.un => run (← `(tactic| apply eval_un))
    | ``Exp.cast => run (← `(tactic| apply eval_cast))
    | ``Exp.pcast => run (← `(tactic| apply eval_pcast))
    | ``Exp.fls => run (← `(tactic| apply eval_fls))
    | ``Exp.ffs => run (← `(tactic| apply eval_ffs))
    | ``Exp.cond => run (← `(tactic| first
        | (apply eval_cond_true2; focus (apply Exists.intro; constructor; cfinish))
        | (apply eval_cond_false2; focus (apply Exists.intro; constructor; cfinish))))
    | ``Exp.low => run (← `(tactic| first
        | (apply Valloc.C.eval_low_pt7; case hm => cfinish)
        | apply Valloc.C.eval_low_pt))
    | ``Exp.ld => run (← `(tactic| apply eval_ld))
    | ``Exp.ldp => run (← `(tactic| apply eval_ldp))
    | ``Exp.padd => run (← `(tactic| apply eval_padd))
    | ``Exp.psub => run (← `(tactic| apply eval_psub))
    | ``Exp.field => run (← `(tactic| apply eval_field))
    | ``Exp.elem => run (← `(tactic| apply eval_elem))
    | ``Exp.call =>
      let .lit (.strVal nm) := (← whnf (e.getAppArgs[0]!)) | throwError "ceval: callee"
      match nm with
      | "tlsf_size" => applyNamed `Valloc.Refine.eval_size
      | "tlsf_is_free" => applyNamed `Valloc.Refine.eval_isFree
      | "tlsf_is_prev_free" => applyNamed `Valloc.Refine.eval_isPrevFree
      | "tlsf_insert_class" => applyNamed `Valloc.Refine.eval_insertClass
      | "tlsf_search_class" => applyNamed `Valloc.Refine.eval_searchClass
      | "tlsf_adjust" => applyNamed `Valloc.Refine.eval_adjust
      | _ => run (← `(tactic| apply eval_call (by rfl) rfl))
    | _ => throwError "ceval: no rule for {c}"
  else if f == ``exec then
    let args := lhs.getAppArgs
    if (← instantiateMVars args[3]!).hasMVar || (← instantiateMVars args[4]!).hasMVar then
      throwError "ceval: state not known yet"
    if let some d := args[5]!.getAppFn.constName? then
      if (`Valloc.C.Dsl).isPrefixOf d then
        let id := mkIdent d
        run (← `(tactic| simp only [$id:ident]))
        return
    let some c ← headCtor (args[5]!) | throwError "ceval: statement not a constructor"
    match c with
    | ``Stmt.skip => run (← `(tactic| exact exec_skip))
    | ``Stmt.seq => run (← `(tactic| apply exec_seq))
    | ``Stmt.decl => run (← `(tactic| apply exec_decl))
    | ``Stmt.assign => run (← `(tactic| apply exec_assign))
    | ``Stmt.st => run (← `(tactic| apply exec_st))
    | ``Stmt.stp => run (← `(tactic| apply exec_stp))
    | ``Stmt.setf => run (← `(tactic| apply exec_setf))
    | ``Stmt.sete => run (← `(tactic| apply exec_sete))
    | ``Stmt.call => run (← `(tactic| apply exec_call))
    | ``Stmt.ite => run (← `(tactic| apply exec_ite_of))
    | ``Stmt.icall => run (← `(tactic| first
        | (apply exec_icall_ext; case hf => cfinish)
        | (apply exec_icall_fn; case hf => cfinish)))
    | _ => throwError "ceval: no rule for {c}"
  else if (f == ``binop || f == ``unop || f == ``truthy || f == ``load || f == ``store ||
      f == ``ptrAdd ||
      f == ``St.obj || f == ``St.word) &&
      (← instantiateMVars lhs).hasMVar then
    throwError "ceval: arguments not known yet"
  else if f == ``callStmt then
    -- inline the small helpers; other calls are left for their spec lemmas
    let args := lhs.getAppArgs
    let .lit (.strVal nm) := (← instantiateMVars args[3]!) | throwError "ceval: callee"
    if (← instantiateMVars args[4]!).hasMVar || (← instantiateMVars args[5]!).hasMVar then
      throwError "ceval: arguments not known yet"
    -- a spec in context comes first
    let saved ← saveState
    try
      Term.withoutErrToSorry (evalTactic (← `(tactic| assumption)))
      return
    catch _ => restoreState saved
    unless inlined.contains nm do throwError "ceval: {nm} has a spec"
    run (← `(tactic| first
      | (apply callStmt_ok_void (by rfl) rfl _ rfl)
      | (apply callStmt_ok_res (by rfl) rfl _ rfl)))
  else if f == ``evalArgs then
    run (← `(tactic| first | exact evalArgs_nil | apply evalArgs_cons))
  else if f == ``binop then
    let args := lhs.getAppArgs
    let some op ← headCtor (args[1]!) | throwError "ceval: op"
    match op with
    | ``BinOp.add => run (← `(tactic| first
        | (refine binop_add64_lt ?_; omega)
        | (refine binop_add32_lt ?_; omega)
        | exact binop_add))
    | ``BinOp.sub => run (← `(tactic| first
        | (refine binop_sub64_le ?_ ?_ <;> omega)
        | (refine binop_sub32_le ?_ ?_ <;> omega)
        | exact binop_sub32 | exact binop_sub64))
    | ``BinOp.mul => run (← `(tactic| first
        | (refine binop_mul64_lt ?_; omega)
        | (refine binop_mul32_lt ?_; omega)
        | exact binop_mul))
    | ``BinOp.div => run (← `(tactic| exact binop_div (by decide)))
    | ``BinOp.mod => run (← `(tactic| exact binop_mod (by decide)))
    | ``BinOp.band => run (← `(tactic| first
        | exact binop_band_7
        | (refine binop_band_compl7 ?_; omega)
        | (refine binop_band_flags ?_ ?_ <;> omega)
        | (refine binop_band_hdr ?_ ?_ ?_ <;> omega)
        | (refine Valloc.Refine.binop_band_clear ?_ ?_ ?_ ?_ <;> omega)
        | exact binop_band))
    | ``BinOp.bor => run (← `(tactic| first
        | (simp only [Nat.reduceAnd, Nat.reduceOr])
        | (refine binop_bor_hdr ?_ ?_ ?_ <;> omega)
        | (refine binop_bor_low ?_ ?_ <;> omega)
        | exact binop_bor))
    | ``BinOp.bxor => run (← `(tactic| exact binop_bxor))
    | ``BinOp.shl => run (← `(tactic| first | apply binop_shl64 | apply binop_shl32))
    | ``BinOp.shr => run (← `(tactic| first | apply binop_shr64 | apply binop_shr32))
    | ``BinOp.lt => run (← `(tactic| exact binop_lt))
    | ``BinOp.le => run (← `(tactic| exact binop_le))
    | ``BinOp.gt => run (← `(tactic| exact binop_gt))
    | ``BinOp.ge => run (← `(tactic| exact binop_ge))
    | ``BinOp.eq => run (← `(tactic| first
        | exact binop_eq | exact binop_eq_null_null | exact binop_eq_ptr_null | exact binop_eq_null_ptr
        | apply Valloc.Refine.binop_eq_pt'))
    | ``BinOp.ne => run (← `(tactic| first
        | exact binop_ne | exact binop_ne_null_null | exact binop_ne_ptr_null | exact binop_ne_null_ptr
        | exact binop_ne_fn_null | exact binop_ne_ext_null
        | apply Valloc.Refine.binop_ne_pt'))
    | _ => throwError "ceval: binop {op}"
  else if f == ``ptrAdd then
    run (← `(tactic| first
      | apply Valloc.Refine.ptrAdd_pt'
      | apply Valloc.Refine.ptrSub_pt_add'
      | apply Valloc.Refine.ptrSub_pt'))
  else if f == ``load then
    run (← `(tactic| first | apply Valloc.Refine.load_pt_ptr' | apply Valloc.Refine.load_pt_int'))
  else if f == ``store then
    run (← `(tactic| first | apply Valloc.Refine.store_pt_ptr' | apply Valloc.Refine.store_pt_int'))
  else if f == ``St.obj || f == ``St.word then
    -- a read after writes: resolve the writes, then use the facts in context
    run (← `(tactic| first
      | (simp (disch := omega) only [Valloc.C.St.setObj_obj, Valloc.C.St.write_obj,
          Valloc.C.St.write_word, Valloc.C.St.setObj_word, if_pos, if_neg, and_true, true_and,
          eq_self_iff_true, if_true, if_false, ite_true, ite_false, and_self, and_false, false_and,
          reduceCtorEq, ↓reduceIte]
         first | assumption | rfl)
      | assumption
      | cword))
  else if f == ``truthy then
    run (← `(tactic| first | exact truthy_bool | exact truthy_int))
  else if f == ``ite then
    if (← instantiateMVars lhs.getAppArgs[1]!).hasMVar then throwError "ceval: condition not known"
    run (← `(tactic| first
      | (rw [if_pos rfl])
      | (rw [if_neg Bool.false_ne_true])
      | (rw [if_pos (by decide)])
      | (rw [if_neg (by decide)])))
    <|> (g.withContext do
      let c ← instantiateMVars lhs.getAppArgs[1]!
      match ← proveBySimp c with
      | some h =>
        let hs ← Term.exprToSyntax h
        run (← `(tactic| rw [if_pos $hs]))
      | none =>
        match ← proveBySimp (mkNot c) with
        | some h =>
          let hs ← Term.exprToSyntax h
          run (← `(tactic| rw [if_neg $hs]))
        | none => throwError "ceval: cannot decide the condition")
  else if f == ``unop then
    run (← `(tactic| first | exact unop_bnot32 | exact unop_bnot64 | exact unop_lnot))
  else throwError "ceval: not an evaluation"

/-- Apply `cevalStep` to every goal it fits, until none does. -/
elab_rules : tactic | `(tactic| ceval) => do
  let mut progress := true
  let mut fuel := 1000
  while progress && fuel > 0 do
    progress := false
    fuel := fuel - 1
    let gs ← getGoals
    let mut out : List MVarId := []
    for g in gs do
      if ← g.isAssigned then continue
      setGoals [g]
      try
        cevalStep
        progress := true
        out := out ++ (← getGoals)
      catch _ =>
        out := out ++ [g]
    setGoals out

end Valloc.C

namespace Valloc.C

theorem PtOk_move {st st' : St} {loc : Nat → Nat} {a a' : Nat} (h : Valloc.Refine.PtOk st loc a')
    (hr : st'.regions = st.regions) (ha : a = a') : Valloc.Refine.PtOk st' loc a := by
  obtain ⟨CR, h1, h2⟩ := h; exact ⟨CR, by rw [hr, ha]; exact h1, by rw [ha]; exact h2⟩

theorem WordsOk_move {st st' : St} {loc : Nat → Nat} {a a' : Nat} (h : Valloc.Refine.WordsOk st loc a')
    (hr : st'.regions = st.regions) (ha : a = a') : Valloc.Refine.WordsOk st' loc a := by
  subst ha; exact h.congr hr

theorem baseOf_move {st st' : St} {loc : Nat → Nat} {a a' : Nat} (h : st.baseOf (loc a') ≤ a')
    (hr : st'.regions = st.regions) (ha : a = a') : st'.baseOf (loc a) ≤ a := by
  subst ha; simp only [St.baseOf, hr]; exact h

theorem baseOf_move2 {st st' : St} {loc : Nat → Nat} {a a' b : Nat} (h : st.baseOf (loc b) ≤ a')
    (hl : loc a = loc b) (hr : st'.regions = st.regions) (ha : a = a') : st'.baseOf (loc a) ≤ a := by
  subst ha; rw [hl]; simp only [St.baseOf, hr]; exact h

theorem HdrOk_move {st st' : St} {loc : Nat → Nat} {a a' : Nat} (h : Valloc.Refine.HdrOk st loc a')
    (hr : st'.regions = st.regions) (ha : a = a') : Valloc.Refine.HdrOk st' loc a := by
  subst ha; obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simp only [St.baseOf, hr]; exact h1, PtOk_move h2 hr rfl, h3⟩

theorem loc_move {loc : Nat → Nat} {a a' b b' : Nat} (h : loc a' = loc b') (ha : a = a') (hb : b = b') :
    loc a = loc b := by subst ha hb; exact h

theorem word_move {st : St} {a a' : Nat} {v : Val} (h : st.word a' = v) (ha : a = a') :
    st.word a = v := by subst ha; exact h

open Lean Elab Tactic Meta in
elab_rules : tactic | `(tactic| cword) => do
  let g ← getMainGoal
  g.withContext do
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 && ty.getAppArgs[1]!.isAppOf ``Valloc.C.St.word do continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      Term.withoutErrToSorry (evalTactic (← `(tactic| exact word_move $h (by omega))))
      return
    catch _ => restoreState saved
  throwError "cword: no fact"

/-- Regions of a state after writes. -/
macro "cregions" : tactic => `(tactic| first
  | rfl | assumption | (apply Eq.symm; assumption)
  | (simp only [Valloc.C.St.write_regions, Valloc.C.St.setObj_regions]; first | rfl | assumption |
      (apply Eq.symm; assumption)))

/-- A pointer fact in context about the same address, up to arithmetic and
states with the same regions. -/
syntax "cfact" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic | `(tactic| cfact) => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar then throwError "cfact: goal not known yet"
  let lem : Option Name :=
    if t.isAppOf ``Valloc.Refine.PtOk then some ``PtOk_move
    else if t.isAppOf ``Valloc.Refine.WordsOk then some ``WordsOk_move
    else if t.isAppOf ``Valloc.Refine.HdrOk then some ``HdrOk_move
    else if t.isAppOfArity ``LE.le 4 && t.getAppArgs[2]!.isAppOf ``Valloc.C.St.baseOf then some ``baseOf_move
    else if t.isAppOfArity ``Eq 3 && t.getAppArgs[0]!.isConstOf ``Nat &&
        t.getAppArgs[1]!.isApp && t.getAppArgs[2]!.isApp &&
        t.getAppArgs[1]!.appFn! == t.getAppArgs[2]!.appFn! then some ``loc_move
    else none
  let some lem := lem | throwError "cfact: not a pointer fact"
  g.withContext do
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let saved ← saveState
    try
      let h ← g.withContext (Term.exprToSyntax d.toExpr)
      let l := mkIdent lem
      if lem == ``loc_move then
        Term.withoutErrToSorry (evalTactic (← `(tactic| exact $l $h (by omega) (by omega))))
      else if lem == ``HdrOk_move then
        Term.withoutErrToSorry (evalTactic (← `(tactic| first
          | exact HdrOk_move $h (by cregions) (by omega)
          | exact HdrOk_move (Valloc.Refine.WordsOk.hdr $h) (by cregions) (by omega))))
      else if lem == ``baseOf_move then
        Term.withoutErrToSorry (evalTactic (← `(tactic| first
          | exact baseOf_move $h (by cregions) (by omega)
          | exact baseOf_move2 $h (by cfact) (by cregions) (by omega))))
      else
        Term.withoutErrToSorry (evalTactic (← `(tactic| exact $l $h (by cregions) (by omega))))
      return
    catch _ => restoreState saved
  throwError "cfact: no fact"

/-- Side goals of symbolic evaluation: facts in context (after normalising
literal masks), array bounds, and simple closed facts. -/
macro "cside1" : tactic => `(tactic| first
  | assumption
  | (simp only [Field.size]; omega)
  | omega
  | rfl
  | (apply Eq.symm; assumption)
  | (simp only [Valloc.C.St.write_regions, Valloc.C.St.setObj_regions]; first | rfl | assumption |
      (apply Eq.symm; assumption))
  | cfact
  | decide
  | (exact Nat.le_refl _)
  | (simp only [Valloc.C.truthy_bool, Valloc.C.truthy_int, Res.ok.injEq, ne_eq,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false, Nat.reduceAnd, Nat.reduceOr,
      Nat.reduceEqDiff, decide_not, Bool.not_true, Bool.not_false]; done)
  | (simp only [Valloc.C.truthy_bool, Valloc.C.truthy_int, Res.ok.injEq, decide_eq_true_eq]
     split <;> first | rfl | decide | (exfalso; omega))
  | (simp only [Valloc.C.truthy_bool, Valloc.C.truthy_int, Res.ok.injEq]; first | rfl |
      (simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not, bne_iff_ne,
        bne_eq_false_iff_eq]; omega))
  | (exact Or.inr rfl)
  | (exact Or.inl ⟨_, _, rfl⟩)
  | (simp only [Field.size])
  | (simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  | (simp only [ne_eq, Valloc.Refine.pto_ne_undef, Valloc.Refine.pt_ne_undef, not_false_eq_true]))

open Lean Elab Tactic Meta in
/-- `cside1` on the main goal, only if it is a proposition. -/
elab_rules : tactic | `(tactic| cside) => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← isProp t do throwError "cside: not a proposition"
  if t.hasMVar then
    -- a fact about an address not known yet would fix the address by guessing
    let lhs := if t.isAppOfArity ``Eq 3 then t.getAppArgs[1]! else t
    if (lhs.isAppOf ``Valloc.C.bindArgs || lhs.isAppOf ``Valloc.C.Fn.result) && !lhs.hasMVar then
      evalTactic (← `(tactic| rfl))
      return
    -- arithmetic with unknowns waits until the unknowns are fixed by a value
    let natRel := (t.isAppOfArity ``Eq 3 && t.getAppArgs[0]!.isConstOf ``Nat) ||
      ((t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4) && t.getAppArgs[0]!.isConstOf ``Nat)
    if natRel then throwError "cside: arithmetic not known yet"
    if (lhs.isAppOf ``Valloc.C.St.word || t.isAppOf ``Valloc.Refine.WordsOk ||
        t.isAppOf ``Valloc.Refine.HdrOk) &&
        (lhs.getAppArgs.back!.hasMVar) then
      throwError "cside: address not known yet"
    evalTactic (← `(tactic| assumption))
  else evalTactic (← `(tactic| cside1))

macro_rules | `(tactic| cfinish) => `(tactic|
  (iterate 8 (ceval; all_goals try cside); (all_goals try cside); done))

/-- Evaluate, discharge side goals, repeat. -/
macro "crun" : tactic => `(tactic| iterate 16 (ceval; all_goals try cside))

end Valloc.C
