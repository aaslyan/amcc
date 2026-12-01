import Valloc.C.Sem

/-!
# Steps

`costS` counts the steps of `exec`: one per statement node and expression
node, the loop iterations the execution actually runs, and the bodies of
the functions it actually calls (directly or through a pointer). An external
call (the region source) is one step. Branches count the branch taken;
expression operands count in full (an upper bound when `&&` or `?:` skip
one).

`boundS` bounds it from the program text alone, for code without loops,
when every function pointer points into a set `T` of functions.
-/

namespace Valloc.C

/-! ## Steps of an execution -/

/-- Steps of evaluating an expression at one fuel level; `rec` is the
same at the level below (for the bodies of expression functions). -/
def costEAux (P : Prog) (rec : Exp → Nat) : Exp → Nat
  | .var _ | .lit _ _ | .named _ _ _ | .null => 1
  | .bin _ a b => 1 + costEAux P rec a + costEAux P rec b
  | .un _ a | .cast _ a | .fls a | .ffs a | .pcast _ a => 1 + costEAux P rec a
  | .field o _ => 1 + costEAux P rec o
  | .cond c a b => 1 + costEAux P rec c + costEAux P rec a + costEAux P rec b
  | .elem a _ b | .ld a b | .ldp a b | .low a b | .padd a b | .psub a b =>
    1 + costEAux P rec a + costEAux P rec b
  | .call f args =>
    1 + costArgsAux P rec args +
      match P.find f with
      | some fn => match fn.result with
        | some r => rec r
        | none => 0
      | none => 0
where
  costArgsAux (P : Prog) (rec : Exp → Nat) : List Exp → Nat
    | [] => 0
    | a :: as => costEAux P rec a + costArgsAux P rec as

/-- Steps of evaluating an expression (it does not depend on the state:
expression functions are named). -/
def costE (P : Prog) : Nat → Exp → Nat
  | 0 => costEAux P fun _ => 0
  | fuel + 1 => costEAux P (costE P fuel)

def costArgs (P : Prog) : Nat → List Exp → Nat
  | 0 => costEAux.costArgsAux P fun _ => 0
  | fuel + 1 => costEAux.costArgsAux P (costE P fuel)

mutual

def costS (P : Prog) (X : Ext) (fuel : Nat) (env : Env) (st : St) : Stmt → Nat
  | .skip => 1
  | .seq a b =>
    costS P X fuel env st a +
      match exec P X fuel env st a with
      | .ok (env', st') => costS P X fuel env' st' b
      | _ => 0
  | .decl _ _ e | .assign _ e => 1 + costE P fuel e
  | .st p o v | .stp p o v => 1 + costE P fuel p + costE P fuel o + costE P fuel v
  | .setf o _ v => 1 + costE P fuel o + costE P fuel v
  | .sete o _ i v => 1 + costE P fuel o + costE P fuel i + costE P fuel v
  | .ite c a b =>
    1 + costE P fuel c +
      match eval P fuel st env c with
      | .ok x => match truthy x with
        | .ok true => costS P X fuel env st a
        | .ok false => costS P X fuel env st b
        | _ => 0
      | _ => 0
  | .loop i w n body =>
    1 + costE P fuel n +
      match eval P fuel st env n with
      | .ok (.int w' k) => if w = w' then costLoop P X fuel i w body k 0 env st else 0
      | _ => 0
  | .call _ f args =>
    1 + costArgs P fuel args +
      match evalArgs P fuel st env args with
      | .ok vs => costCall P X fuel f vs st
      | _ => 0
  | .icall _ fp args =>
    1 + costArgs P fuel args + costE P fuel fp +
      match evalArgs P fuel st env args, eval P fuel st env fp with
      | .ok vs, .ok (.fn f) => costCall P X fuel f vs st
      | _, _ => 0
termination_by s => (fuel, sizeOf s, 0)
decreasing_by all_goals first
  | (apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega)
  | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
  | (apply Prod.Lex.left; omega)

def costLoop (P : Prog) (X : Ext) (fuel : Nat) (i : String) (w : W) (body : Stmt) (k j : Nat)
    (env : Env) (st : St) : Nat :=
  if h : j < k then
    1 + costS P X fuel (env.set i (.int w j)) st body +
      match exec P X fuel (env.set i (.int w j)) st body with
      | .ok (env', st') => costLoop P X fuel i w body k (j + 1) env' st'
      | _ => 0
  else 1
termination_by (fuel, sizeOf body, k - j + 1)
decreasing_by all_goals first
  | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
  | (apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega)

def costCall (P : Prog) (X : Ext) (fuel : Nat) (f : String) (vs : List Val) (st : St) : Nat :=
  match fuel with
  | 0 => 1
  | fuel' + 1 =>
    match P.find f with
    | some fn =>
      match bindArgs fn.params vs with
      | some env =>
        1 + costS P X fuel' env st fn.body +
          match exec P X fuel' env st fn.body with
          | .ok (_, _) => match fn.result with
            | some r => costE P fuel' r
            | none => 0
          | _ => 0
      | none => 1
    | none => 1
termination_by (fuel, 0, 0)
decreasing_by all_goals (apply Prod.Lex.left; omega)

end

/-! ## A bound from the text -/

/-- The largest of `g` over the names in `T`. -/
def maxOver (T : List String) (g : String → Nat) : Nat := T.foldr (fun f m => max (g f) m) 0

theorem le_maxOver {T : List String} {g : String → Nat} {f : String} (h : f ∈ T) : g f ≤ maxOver T g := by
  induction T with
  | nil => cases h
  | cons a T ih =>
    simp only [maxOver, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A bound on `costS` at one fuel level, given the bound `bc` on calls at
that level. -/
def boundSAux (P : Prog) (T : List String) (bc : String → Nat) (fuel : Nat) : Stmt → Nat
  | .skip => 1
  | .seq a b => boundSAux P T bc fuel a + boundSAux P T bc fuel b
  | .decl _ _ e | .assign _ e => 1 + costE P fuel e
  | .st p o v | .stp p o v => 1 + costE P fuel p + costE P fuel o + costE P fuel v
  | .setf o _ v => 1 + costE P fuel o + costE P fuel v
  | .sete o _ i v => 1 + costE P fuel o + costE P fuel i + costE P fuel v
  | .ite c a b => 1 + costE P fuel c + max (boundSAux P T bc fuel a) (boundSAux P T bc fuel b)
  | .loop _ _ _ _ => 0
  | .call _ f args => 1 + costArgs P fuel args + bc f
  | .icall _ fp args => 1 + costArgs P fuel args + costE P fuel fp + maxOver T bc

/-- A bound on `costCall`, for code without loops, function pointers into `T`. -/
def boundCall (P : Prog) (T : List String) : Nat → String → Nat
  | 0, _ => 1
  | fuel + 1, f =>
    match P.find f with
    | some fn =>
      1 + boundSAux P T (boundCall P T fuel) fuel fn.body +
        match fn.result with
        | some r => costE P fuel r
        | none => 0
    | none => 1

def boundS (P : Prog) (T : List String) (fuel : Nat) : Stmt → Nat :=
  boundSAux P T (boundCall P T fuel) fuel

/-- No loops in a statement, given the answer `lc` for calls at that level. -/
def lfSAux (T : List String) (lc : String → Bool) : Stmt → Bool
  | .seq a b | .ite _ a b => lfSAux T lc a && lfSAux T lc b
  | .loop _ _ _ _ => false
  | .call _ f _ => lc f
  | .icall _ _ _ => T.all lc
  | _ => true

/-- The code reachable from a call has no loops (pointer targets in `T`). -/
def lfCall (P : Prog) (T : List String) : Nat → String → Bool
  | 0, _ => true
  | fuel + 1, f =>
    match P.find f with
    | some fn => lfSAux T (lfCall P T fuel) fn.body
    | none => true

def lfS (P : Prog) (T : List String) (fuel : Nat) : Stmt → Bool := lfSAux T (lfCall P T fuel)

end Valloc.C
