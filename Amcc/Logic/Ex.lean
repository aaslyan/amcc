import Amcc.Logic.Basic
import Amcc.Logic.Loop

/-!
# Running a block, a loop, a call

Symbolic execution of AMCC statement lists against the evaluator, by a
continuation predicate (`Ex prog c ss σ Q`: the block runs from `σ` and ends
in a state and outcome satisfying `Q`), with the rule for each statement
form; the simulation rule for a bounded loop against a model's `loopN`
(`loop_sim`, `ex_forN_sim`); and entering and calling a function
(`callAt_none`, `callAt_some`, `callAt_val`, `ex_call`, `ex_call_to`).

Moved from `Containers/OrdList/TreeC.lean` (the exchange's `Store/C/TreeC.lean`),
where it carried the tree's simulations; the generated `Rbtree` and the hash
index use it too. Nothing here depends on how a pointer is encoded.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Exec

open CSubset Amcc.Logic

variable {prog : Program}

/-! ## Blocks with any outcome -/

/-- How a body runs its callees. -/
abbrev Cl := Stmt → CSubset.Store → Except Err (CSubset.Store × Outcome)

/-- The block `ss` runs from `σ` to a store and an outcome satisfying `Q`. -/
def Ex (prog : Program) (c : Cl) (ss : List Stmt) (σ : CSubset.Store) (Q : CSubset.Store → Outcome → Prop) : Prop :=
  ∃ σ' o, execAt prog c (Stmt.block ss) σ = .ok (σ', o) ∧ Q σ' o

section ex
variable {c : Cl} {Q : CSubset.Store → Outcome → Prop} {σ : CSubset.Store} {as : List Stmt}

theorem ex_nil (h : Q σ .normal) : Ex prog c [] σ Q := ⟨σ, .normal, rfl, h⟩

theorem ex_cons {a : Stmt} {σ₁ : CSubset.Store} (h : execAt prog c a σ = .ok (σ₁, .normal))
    (k : Ex prog c as σ₁ Q) : Ex prog c (a :: as) σ Q := by
  obtain ⟨σ', o, h', q⟩ := k
  exact ⟨σ', o, by rw [x_block_cons h, h'], q⟩

theorem ex_ret {a : Stmt} {σ₁ : CSubset.Store} {v : Option Value}
    (h : execAt prog c a σ = .ok (σ₁, .ret v)) (q : Q σ₁ (.ret v)) : Ex prog c (a :: as) σ Q :=
  ⟨σ₁, .ret v, x_block_cons_ret h, q⟩

theorem ex_blk {ss : List Stmt} (k : Ex prog c (ss ++ as) σ Q) : Ex prog c (Stmt.block ss :: as) σ Q := by
  obtain ⟨σ', o, h', q⟩ := k
  exact ⟨σ', o, by rw [x_block_flatten, h'], q⟩

theorem ex_skip (k : Ex prog c as σ Q) : Ex prog c (.skip :: as) σ Q := ex_cons rfl k

theorem ex_cond {e : Expr} {a b : Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : Ex prog c ((if β then a else b) :: as) σ Q) : Ex prog c (.cond e a b :: as) σ Q := by
  obtain ⟨σ', o, h', q⟩ := k
  refine ⟨σ', o, ?_, q⟩
  rw [execAt_block_cons', execAt_seq'] at h' ⊢
  cases β
  · rw [x_cond_false he]; exact h'
  · rw [x_cond_true he]; exact h'

theorem ex_if {e : Expr} {ss₁ ss₂ : List Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : Ex prog c ((if β then ss₁ else ss₂) ++ as) σ Q) :
    Ex prog c (.cond e (Stmt.block ss₁) (Stmt.block ss₂) :: as) σ Q := by
  refine ex_cond he ?_
  cases β
  · exact ex_blk k
  · exact ex_blk k

theorem ex_when {e : Expr} {ss : List Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : Ex prog c ((if β then ss else []) ++ as) σ Q) : Ex prog c (Stmt.when e (Stmt.block ss) :: as) σ Q := by
  refine ex_cond he ?_
  cases β
  · exact ex_skip k
  · exact ex_blk k

/-- **A join point.** The statement `a` finishes normally in a state
satisfying `P`; the rest of the block continues from any such state. -/
theorem ex_join {a : Stmt} {P : Mem → Env → Prop}
    (h : Ex prog c [a] σ (fun σ' o => o = .normal ∧ P σ'.toMem σ'.loc))
    (k : ∀ m' loc', P m' loc' → Ex prog c as (m'.toStore loc') Q) : Ex prog c (a :: as) σ Q := by
  obtain ⟨σ', o, h1, rfl, hP⟩ := h
  have := k _ _ hP
  rw [Store.toMem_toStore] at this
  exact ex_cons h1 this

theorem ex_forN_ret {x : Ident} {b : Index} {body : Stmt} {n : Nat} {σ' : CSubset.Store}
    {v : Option Value} (hb : evalIndex σ b = .ok n)
    (h : forLoop (execAt prog c body) x 0 n σ = .ok (σ', .ret v)) (q : Q σ' (.ret v)) :
    Ex prog c (.forN x b body :: as) σ Q :=
  ex_ret (by rw [x_forN hb]; exact h) q

theorem ex_forN_normal {x : Ident} {b : Index} {body : Stmt} {n : Nat} {σ' : CSubset.Store}
    (hb : evalIndex σ b = .ok n) (h : forLoop (execAt prog c body) x 0 n σ = .ok (σ', .normal))
    (k : Ex prog c as σ' Q) : Ex prog c (.forN x b body :: as) σ Q :=
  ex_cons (by rw [x_forN hb]; exact h) k

end ex

/-- What one iteration of a C loop body establishes when the model's body
returns `cr`: a return related by `Qr`, or a continuation related by `Rel`. -/
def LoopPost {S R : Type} (Rel : S → CSubset.Store → Prop) (Qr : R → CSubset.Store → Option Value → Prop)
    (cr : Ctl S R) (σ' : CSubset.Store) (o : Outcome) : Prop :=
  match cr with
  | .ret r => ∃ v, o = .ret v ∧ Qr r σ' v
  | .next s' => o = .normal ∧ Rel s' σ'

/-- **The `forN` rule, as a simulation of `loopN`.** If every iteration of
the C body simulates one step of the model's loop body from related states
(returning where the model returns, continuing related where it continues),
the C loop simulates `loopN`: either it returns where the model's loop
returns, or it runs out of iterations in a state related to one where the
model runs `fin`. -/
theorem loop_sim {S R : Type} {c : Cl} {x : Ident} {ss : List Stmt}
    (mb : S → Option (Ctl S R)) (fin : S → Option R)
    (Rel : S → CSubset.Store → Prop) (Qr : R → CSubset.Store → Option Value → Prop)
    (hx : ∀ s σ w, Rel s σ → Rel s (σ.setLocal x w))
    (hstep : ∀ s σ cr, Rel s σ → mb s = some cr → Ex prog c ss σ (LoopPost Rel Qr cr)) :
    ∀ n i s σ r, Rel s σ → loopN mb fin n s = some r →
      ∃ σ' o, forLoop (execAt prog c (Stmt.block ss)) x i n σ = .ok (σ', o) ∧
        ((∃ v, o = .ret v ∧ Qr r σ' v) ∨ (o = .normal ∧ ∃ s', fin s' = some r ∧ Rel s' σ')) := by
  intro n
  induction n with
  | zero =>
    intro i s σ r hr h
    exact ⟨_, _, rfl, Or.inr ⟨rfl, s, h, hx _ _ _ hr⟩⟩
  | succ n ih =>
    intro i s σ r hr h
    simp only [loopN] at h
    cases hm : mb s with
    | none => rw [hm] at h; cases h
    | some cr =>
      rw [hm] at h
      obtain ⟨σ₁, o, h1, q⟩ := hstep s _ cr (hx _ _ (.u32 (UInt32.ofNat i)) hr) hm
      cases cr with
      | ret r' =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨v, rfl, q⟩ := q
        exact ⟨σ₁, _, by simp only [forLoop, h1, bind, Except.bind], Or.inl ⟨v, rfl, q⟩⟩
      | next s' =>
        obtain ⟨rfl, q⟩ := q
        obtain ⟨σ', o', h2, q'⟩ := ih (i + 1) s' σ₁ r q h
        exact ⟨σ', o', by simp only [forLoop, h1, bind, Except.bind]; exact h2, q'⟩

/-- A `forN` statement simulating a model loop, as a step of a block. -/
theorem ex_forN_sim {S R : Type} {c : Cl} {σ : CSubset.Store} {as : List Stmt}
    {Q : CSubset.Store → Outcome → Prop} {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat}
    (mb : S → Option (Ctl S R)) (fin : S → Option R)
    (Rel : S → CSubset.Store → Prop) (Qr : R → CSubset.Store → Option Value → Prop)
    (hb : evalIndex σ bd = .ok n) (hx : ∀ s σ w, Rel s σ → Rel s (σ.setLocal x w))
    (hstep : ∀ s σ cr, Rel s σ → mb s = some cr → Ex prog c ss σ (LoopPost Rel Qr cr))
    {s0 : S} {r : R} (h0 : Rel s0 σ) (hl : loopN mb fin n s0 = some r)
    (hret : ∀ σ' v, Qr r σ' v → Q σ' (.ret v))
    (hfin : ∀ s' σ', fin s' = some r → Rel s' σ' → Ex prog c as σ' Q) :
    Ex prog c (.forN x bd (Stmt.block ss) :: as) σ Q := by
  obtain ⟨σ', o, h1, ⟨v, rfl, q⟩ | ⟨rfl, s', hf, hr⟩⟩ :=
    loop_sim mb fin Rel Qr hx hstep n 0 s0 σ r h0 hl
  · exact ex_forN_ret hb h1 (hret _ _ q)
  · exact ex_forN_normal hb h1 (hfin s' σ' hf hr)

/-! ## Blocks that stop at a trap

`Tp prog c ss σ`: the block stops at a trap. A refused allocation that the
generated code turns into `trap` (`amc`'s `FatalErrorExit`) is a run of this
kind; the call specifications say which, and when. -/

/-- The block `ss` stops at a trap from `σ`. -/
def Tp (prog : Program) (c : Cl) (ss : List Stmt) (σ : CSubset.Store) : Prop :=
  ∃ k, execAt prog c (Stmt.block ss) σ = .error (.trap k)

section tp
variable {c : Cl} {σ : CSubset.Store} {as : List Stmt}

theorem tp_cons {a : Stmt} {σ₁ : CSubset.Store} (h : execAt prog c a σ = .ok (σ₁, .normal))
    (k : Tp prog c as σ₁) : Tp prog c (a :: as) σ := by
  obtain ⟨k', h'⟩ := k
  exact ⟨k', by rw [x_block_cons h, h']⟩

theorem tp_head {a : Stmt} {k : Nat} (h : execAt prog c a σ = .error (.trap k)) : Tp prog c (a :: as) σ := by
  refine ⟨k, ?_⟩
  rw [execAt_block_cons', execAt_seq']
  simp only [h, bind, Except.bind]

theorem tp_blk {ss : List Stmt} (k : Tp prog c (ss ++ as) σ) : Tp prog c (Stmt.block ss :: as) σ := by
  obtain ⟨k', h'⟩ := k
  exact ⟨k', by rw [x_block_flatten, h']⟩

theorem tp_cond {e : Expr} {a b : Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : Tp prog c ((if β then a else b) :: as) σ) : Tp prog c (.cond e a b :: as) σ := by
  obtain ⟨k', h'⟩ := k
  refine ⟨k', ?_⟩
  rw [execAt_block_cons', execAt_seq'] at h' ⊢
  cases β
  · rw [x_cond_false he]; exact h'
  · rw [x_cond_true he]; exact h'

theorem tp_when {e : Expr} {ss : List Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : Tp prog c ((if β then ss else []) ++ as) σ) : Tp prog c (Stmt.when e (Stmt.block ss) :: as) σ := by
  refine tp_cond he ?_
  cases β
  · exact tp_cons rfl k
  · exact tp_blk k

end tp

/-- A loop's counter set in a frame is set in the frame. -/
theorem toStore_setLocal (m : Mem) (loc : Env) (x : Ident) (v : Value) :
    (m.toStore loc).setLocal x v = m.toStore (loc.set x v) := rfl

/-! ## Calls -/

/-- The callee of a body run at budget `d`. -/
def cl (prog : Program) : Nat → Cl
  | 0 => fun _ _ => .error .depth
  | d + 1 => execStmt prog d

theorem execStmt_cl (d : Nat) : execStmt prog d = execAt prog (cl prog d) := by
  cases d <;> rfl

/-- The value a call returns, from its body's outcome. -/
def outV : Outcome → Option Value
  | .normal => none
  | .ret v => v

/-- Entering a function: its body, run at the budget of the call. -/
theorem callAt_ex {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {R : Mem → Option Value → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss)
    (h : Ex prog (cl prog d) ss (m.toStore fr) (fun σ o => R σ.toMem (outV o))) :
    ∃ m' r, callAt prog d m f args = .ok (m', r) ∧ R m' r := by
  obtain ⟨σ', o, h1, h2⟩ := h
  refine ⟨σ'.toMem, outV o, ?_, h2⟩
  simp only [callAt, hlk, hfr, bind, Except.bind, execStmt_cl, hb, h1]
  cases o <;> rfl

/-- Entering a function that returns nothing. -/
theorem callAt_none {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {P : Mem → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss)
    (h : Ex prog (cl prog d) ss (m.toStore fr) (fun σ o => outV o = none ∧ P σ.toMem)) :
    ∃ m', callAt prog d m f args = .ok (m', none) ∧ P m' := by
  obtain ⟨m', r, hc, rfl, hP⟩ := callAt_ex (R := fun m' r => r = none ∧ P m') hlk hfr hb h
  exact ⟨m', hc, hP⟩

/-- Entering a function that returns a value. -/
theorem callAt_some {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {P : Mem → Value → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss)
    (h : Ex prog (cl prog d) ss (m.toStore fr) (fun σ o => ∃ v, outV o = some v ∧ P σ.toMem v)) :
    ∃ m' v, callAt prog d m f args = .ok (m', some v) ∧ P m' v := by
  obtain ⟨m', r, hc, v, rfl, hP⟩ := callAt_ex (R := fun m' r => ∃ v, r = some v ∧ P m' v) hlk hfr hb h
  exact ⟨m', v, hc, hP⟩

/-- Entering a function that reads only and returns `w`. -/
theorem callAt_val {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {w : Value}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss)
    (h : Ex prog (cl prog d) ss (m.toStore fr) (fun σ o => σ.toMem = m ∧ outV o = some w)) :
    callAt prog d m f args = .ok (m, some w) := by
  obtain ⟨m', r, hc, rfl, rfl⟩ := callAt_ex (R := fun m' r => m' = m ∧ r = some w) hlk hfr hb h
  exact hc

theorem ex_call {d : Nat} {m m' : Mem} {loc : Env} {f : Ident} {args : List Expr} {vs : List Value}
    {r : Option Value} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs) (hcall : callAt prog d m f vs = .ok (m', r))
    (k : Ex prog (cl prog (d + 1)) as (m'.toStore loc) Q) :
    Ex prog (cl prog (d + 1)) (.call none f args :: as) (m.toStore loc) Q :=
  ex_cons (x_call_none hargs hcall) k

theorem ex_call_to {d : Nat} {m m' : Mem} {loc : Env} {x f : Ident} {args : List Expr}
    {vs : List Value} {v : Value} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hx : (loc.get? x).isSome)
    (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hcall : callAt prog d m f vs = .ok (m', some v))
    (k : Ex prog (cl prog (d + 1)) as (m'.toStore (loc.set x v)) Q) :
    Ex prog (cl prog (d + 1)) (.call (some x) f args :: as) (m.toStore loc) Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_call_some hv0 hargs hcall) k

theorem args1 {σ : CSubset.Store} {e : Expr} {v : Value} (h : evalExpr σ e = .ok v) :
    [e].mapM (evalExpr σ) = .ok [v] := mapM_evalExpr_cons h rfl

theorem args2 {σ : CSubset.Store} {e e' : Expr} {v v' : Value} (h : evalExpr σ e = .ok v)
    (h' : evalExpr σ e' = .ok v') : [e, e'].mapM (evalExpr σ) = .ok [v, v'] :=
  mapM_evalExpr_cons h (mapM_evalExpr_cons h' rfl)

theorem args3 {σ : CSubset.Store} {e e' e'' : Expr} {v v' v'' : Value} (h : evalExpr σ e = .ok v)
    (h' : evalExpr σ e' = .ok v') (h'' : evalExpr σ e'' = .ok v'') :
    [e, e', e''].mapM (evalExpr σ) = .ok [v, v', v''] :=
  mapM_evalExpr_cons h (mapM_evalExpr_cons h' (mapM_evalExpr_cons h'' rfl))

/-! ## Locals -/

theorem Env.set_set (e : Env) (x : Ident) (v w : Value) : (e.set x v).set x w = e.set x w := by
  induction e with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, u⟩ := hd
    by_cases h : k = x
    · simp [Env.set, h]
    · simp [Env.set, h, ih]

theorem get?_set_isSome {e : Env} {x y : Ident} {v : Value} (h : (e.get? y).isSome) :
    ((e.set x v).get? y).isSome := by rw [Env.isSome_get?_set]; exact h

section gen
variable {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem} {loc : Env}

theorem s_var {x : Ident} {e : Expr} {w : Value} (hx : (loc.get? x).isSome)
    (he : evalExpr (m.toStore loc) e = .ok w) (k : Ex prog c as (m.toStore (loc.set x w)) Q) :
    Ex prog c (.assign (.var x) e :: as) (m.toStore loc) Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_set_var hv0 he) k

theorem ex_ifB {e : Expr} {b : Bool} {ss₁ ss₂ : List Stmt}
    (he : evalExpr (m.toStore loc) e = .ok (.bool b))
    (ht : b = true → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hf : b = false → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond e (Stmt.block ss₁) (Stmt.block ss₂) :: as) (m.toStore loc) Q := by
  refine ex_if he ?_
  cases b
  · exact hf rfl
  · exact ht rfl

theorem ex_whenB {e : Expr} {b : Bool} {ss : List Stmt}
    (he : evalExpr (m.toStore loc) e = .ok (.bool b))
    (ht : b = true → Ex prog c (ss ++ as) (m.toStore loc) Q)
    (hf : b = false → Ex prog c as (m.toStore loc) Q) :
    Ex prog c (Stmt.when e (Stmt.block ss) :: as) (m.toStore loc) Q := by
  refine ex_when he ?_
  cases b
  · exact hf rfl
  · exact ht rfl

end gen

theorem bind_some {β γ : Type} {x : Option β} {f : β → Option γ} {r : γ} (h : (x >>= f) = some r) :
    ∃ a, x = some a ∧ f a = some r := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem ite_bind_some {β γ : Type} {c : Prop} [Decidable c] {A B : Option β} {f : β → Option γ}
    {r : γ} (h : (if c then A >>= f else B >>= f) = some r) :
    ∃ a, (if c then A else B) = some a ∧ f a = some r := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢; exact bind_some h
  · rw [if_neg hc] at h ⊢; exact bind_some h

/-! ## Guarded loops -/

/-- **The `forW` loop rule, by an invariant.** `I i σ` holds before
iteration `i < N`; each iteration either leaves (the guard is false), in a
state satisfying `E`, or runs the body normally into `I (i + 1)`; running out
of iterations (`i = N`) also satisfies `E`. -/
theorem forLoopW_inv {body : CSubset.Store → Except Err (CSubset.Store × Outcome)} {g : Expr} {x : Ident}
    {N : Nat} (I : Nat → CSubset.Store → Prop) (E : CSubset.Store → Prop)
    (hstep : ∀ i σ, i < N → I i σ →
      (evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g = .ok (.bool false) ∧ E (σ.setLocal x (.u32 (UInt32.ofNat i)))) ∨
      (evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g = .ok (.bool true) ∧
        ∃ σ₁, body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .ok (σ₁, .normal) ∧ I (i + 1) σ₁))
    (hend : ∀ σ, I N σ → E (σ.setLocal x (.u32 (UInt32.ofNat N)))) :
    ∀ rem i σ, i + rem = N → I i σ → ∃ σ', forLoopW body g x i rem σ = .ok (σ', .normal) ∧ E σ'
  | 0, i, σ, he, h => ⟨_, rfl, by simp at he; subst he; exact hend σ h⟩
  | rem + 1, i, σ, he, h => by
    rcases hstep i σ (by omega) h with ⟨hg, hE⟩ | ⟨hg, σ₁, hb, h₁⟩
    · exact ⟨_, by simp only [forLoopW, hg, bind, Except.bind], hE⟩
    · obtain ⟨σ', hl, hE⟩ := forLoopW_inv I E hstep hend rem (i + 1) σ₁ (by omega) h₁
      exact ⟨σ', by simp only [forLoopW, hg, hb, bind, Except.bind, hl], hE⟩

/-- A `forW` statement run by an invariant, as a step of a block. -/
theorem ex_forW_inv {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {x : Ident} {bd : Index} {g : Expr} {ss : List Stmt} {n : Nat} (hb : evalIndex σ bd = .ok n)
    (I : Nat → CSubset.Store → Prop) (E : CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      (evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g = .ok (.bool false) ∧ E (σ.setLocal x (.u32 (UInt32.ofNat i)))) ∨
      (evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g = .ok (.bool true) ∧
        Ex prog c ss (σ.setLocal x (.u32 (UInt32.ofNat i))) (fun σ₁ o => o = .normal ∧ I (i + 1) σ₁)))
    (hend : ∀ σ, I n σ → E (σ.setLocal x (.u32 (UInt32.ofNat n))))
    (h0 : I 0 σ) (k : ∀ σ', E σ' → Ex prog c as σ' Q) :
    Ex prog c (.forW x bd g (Stmt.block ss) :: as) σ Q := by
  obtain ⟨σ', hl, he⟩ := forLoopW_inv (body := execAt prog c (Stmt.block ss)) (N := n) I E (fun i σ hi h => by
      rcases hstep i σ hi h with h1 | ⟨hg, σ₁, o, hb', rfl, h₁⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hg, σ₁, hb', h₁⟩) hend n 0 σ (by omega) h0
  exact ex_cons (by simp only [execAt, hb, bind, Except.bind]; exact hl) (k σ' he)

/-- A call that stops at a trap stops its caller, with the same code. -/
theorem x_call_trap {d : Nat} {m : Mem} {loc : Env} {dst : Option Ident} {f : Ident} {args : List Expr}
    {vs : List Value} {k : Nat} (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hcall : callAt prog d m f vs = .error (.trap k)) :
    execAt prog (cl prog (d + 1)) (.call dst f args) (m.toStore loc) = .error (.trap k) := by
  simp only [callAt, bind, Except.bind] at hcall
  simp only [execAt, hargs, Mem.toStore_toMem, cl, bind, Except.bind]
  revert hcall
  cases lookupFun prog f with
  | error e => intro h; simpa using h
  | ok fd =>
    simp only
    cases buildFrame m fd vs with
    | error e => intro h; simpa using h
    | ok fr =>
      simp only
      cases execStmt prog d fd.body (m.toStore fr) with
      | error e => intro h; simpa using h
      | ok r => obtain ⟨σ', o⟩ := r; cases o <;> intro h <;> simp at h

/-- A call that stops at a trap stops its caller. -/
theorem tp_call {as : List Stmt} {d : Nat} {m : Mem} {loc : Env} {dst : Option Ident} {f : Ident} {args : List Expr}
    {vs : List Value} {k : Nat} (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hcall : callAt prog d m f vs = .error (.trap k)) :
    Tp prog (cl prog (d + 1)) (.call dst f args :: as) (m.toStore loc) :=
  tp_head (x_call_trap hargs hcall)

/-- Entering a function whose body stops at a trap. -/
theorem callAt_tp {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss) (h : Tp prog (cl prog d) ss (m.toStore fr)) :
    ∃ k, callAt prog d m f args = .error (.trap k) := by
  obtain ⟨k, h1⟩ := h
  exact ⟨k, by simp only [callAt, hlk, hfr, bind, Except.bind, execStmt_cl, hb, h1]⟩


/-! ## `forN` by an invariant -/

theorem forLoop_inv {body : CSubset.Store → Except Err (CSubset.Store × Outcome)} {x : Ident} {N : Nat}
    (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < N → I i σ → ∃ σ₁, body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .ok (σ₁, .normal) ∧ I (i + 1) σ₁) :
    ∀ rem i σ, i + rem = N → I i σ →
      ∃ σN, I N σN ∧ forLoop body x i rem σ = .ok (σN.setLocal x (.u32 (UInt32.ofNat N)), .normal)
  | 0, i, σ, he, h => ⟨σ, by simpa using he ▸ h, by simp at he; subst he; rfl⟩
  | rem + 1, i, σ, he, h => by
    obtain ⟨σ₁, hb, h₁⟩ := hstep i σ (by omega) h
    obtain ⟨σN, hN, hl⟩ := forLoop_inv I hstep rem (i + 1) σ₁ (by omega) h₁
    exact ⟨σN, hN, by simp only [forLoop, hb, bind, Except.bind, hl]⟩

/-- A `forN` statement run by an invariant, as a step of a block. The
counter holds the trip count afterwards. -/
theorem ex_forN_inv {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat} (hb : evalIndex σ bd = .ok n)
    (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      Ex prog c ss (σ.setLocal x (.u32 (UInt32.ofNat i))) (fun σ₁ o => o = .normal ∧ I (i + 1) σ₁))
    (h0 : I 0 σ) (k : ∀ σ', I n σ' → Ex prog c as (σ'.setLocal x (.u32 (UInt32.ofNat n))) Q) :
    Ex prog c (.forN x bd (Stmt.block ss) :: as) σ Q := by
  obtain ⟨σN, hN, hl⟩ := forLoop_inv (body := execAt prog c (Stmt.block ss)) (x := x) (N := n) I
    (fun i σ hi h => by
      obtain ⟨σ₁, o, hb', rfl, h₁⟩ := hstep i σ hi h
      exact ⟨σ₁, hb', h₁⟩) n 0 σ (by omega) h0
  exact ex_forN_normal hb hl (k σN hN)

/-! ## Running to the end or to a trap

`ExT`: the block runs to a state satisfying `Q`, or stops at a trap. A body
that calls something which may trap (a refused allocation) is specified this
way. -/

def ExT (prog : Program) (c : Cl) (ss : List Stmt) (σ : CSubset.Store) (Q : CSubset.Store → Outcome → Prop) : Prop :=
  Ex prog c ss σ Q ∨ Tp prog c ss σ

section ext
variable {c : Cl} {Q : CSubset.Store → Outcome → Prop} {σ : CSubset.Store} {as : List Stmt}

theorem ext_cons {a : Stmt} {σ₁ : CSubset.Store} (h : execAt prog c a σ = .ok (σ₁, .normal))
    (k : ExT prog c as σ₁ Q) : ExT prog c (a :: as) σ Q := by
  rcases k with k | k
  · exact Or.inl (ex_cons h k)
  · exact Or.inr (tp_cons h k)

theorem ext_when {e : Expr} {ss : List Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : ExT prog c ((if β then ss else []) ++ as) σ Q) : ExT prog c (Stmt.when e (Stmt.block ss) :: as) σ Q := by
  rcases k with k | k
  · exact Or.inl (ex_when he k)
  · exact Or.inr (tp_when he k)

theorem ext_ret {a : Stmt} {σ₁ : CSubset.Store} {v : Option Value}
    (h : execAt prog c a σ = .ok (σ₁, .ret v)) (q : Q σ₁ (.ret v)) : ExT prog c (a :: as) σ Q :=
  Or.inl (ex_ret h q)

theorem ext_svar {m : Mem} {loc : Env} {x : Ident} {e : Expr} {w : Value} (hx : (loc.get? x).isSome)
    (he : evalExpr (m.toStore loc) e = .ok w) (k : ExT prog c as (m.toStore (loc.set x w)) Q) :
    ExT prog c (.assign (.var x) e :: as) (m.toStore loc) Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ext_cons (x_set_var hv0 he) k

end ext

/-- Entering a function whose body runs to a value or to a trap. -/
theorem callAt_ext {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {P : Mem → Value → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr) (hb : fd.body = Stmt.block ss)
    (h : ExT prog (cl prog d) ss (m.toStore fr) (fun σ o => ∃ v, outV o = some v ∧ P σ.toMem v)) :
    (∃ m' v, callAt prog d m f args = .ok (m', some v) ∧ P m' v) ∨ ∃ k, callAt prog d m f args = .error (.trap k) := by
  rcases h with h | h
  · exact Or.inl (callAt_some hlk hfr hb h)
  · exact Or.inr (callAt_tp hlk hfr hb h)

/-! ## Running to the end or to a named trap

`ExK … T`: the block runs to a state satisfying `Q`, or stops at a trap whose
code `T` allows. `T := fun _ => False` says it does not trap. -/

def TpK (prog : Program) (c : Cl) (ss : List Stmt) (σ : CSubset.Store) (T : Nat → Prop) : Prop :=
  ∃ k, T k ∧ execAt prog c (Stmt.block ss) σ = .error (.trap k)

def ExK (prog : Program) (c : Cl) (ss : List Stmt) (σ : CSubset.Store) (Q : CSubset.Store → Outcome → Prop)
    (T : Nat → Prop) : Prop :=
  Ex prog c ss σ Q ∨ TpK prog c ss σ T

section exk
variable {c : Cl} {Q Q' : CSubset.Store → Outcome → Prop} {σ : CSubset.Store} {as : List Stmt} {T : Nat → Prop}

theorem exk_mono (h : ExK prog c as σ Q T) (hq : ∀ σ' o, Q σ' o → Q' σ' o) : ExK prog c as σ Q' T := by
  rcases h with ⟨σ', o, h1, h2⟩ | h
  · exact Or.inl ⟨σ', o, h1, hq _ _ h2⟩
  · exact Or.inr h

theorem exk_cons {a : Stmt} {σ₁ : CSubset.Store} (h : execAt prog c a σ = .ok (σ₁, .normal))
    (k : ExK prog c as σ₁ Q T) : ExK prog c (a :: as) σ Q T := by
  rcases k with k | ⟨k', hk, h'⟩
  · exact Or.inl (ex_cons h k)
  · exact Or.inr ⟨k', hk, by rw [x_block_cons h, h']⟩

theorem exk_ret {a : Stmt} {σ₁ : CSubset.Store} {v : Option Value}
    (h : execAt prog c a σ = .ok (σ₁, .ret v)) (q : Q σ₁ (.ret v)) : ExK prog c (a :: as) σ Q T :=
  Or.inl (ex_ret h q)

theorem exk_head {a : Stmt} {k : Nat} (hk : T k) (h : execAt prog c a σ = .error (.trap k)) :
    ExK prog c (a :: as) σ Q T := by
  refine Or.inr ⟨k, hk, ?_⟩
  rw [execAt_block_cons', execAt_seq']
  simp only [h, bind, Except.bind]

theorem exk_cond {e : Expr} {a b : Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : ExK prog c ((if β then a else b) :: as) σ Q T) : ExK prog c (.cond e a b :: as) σ Q T := by
  rcases k with k | ⟨k', hk, h'⟩
  · exact Or.inl (ex_cond he k)
  · refine Or.inr ⟨k', hk, ?_⟩
    rw [execAt_block_cons', execAt_seq'] at h' ⊢
    cases β
    · rw [x_cond_false he]; exact h'
    · rw [x_cond_true he]; exact h'

theorem exk_blk {ss : List Stmt} (k : ExK prog c (ss ++ as) σ Q T) : ExK prog c (Stmt.block ss :: as) σ Q T := by
  rcases k with k | ⟨k', hk, h'⟩
  · exact Or.inl (ex_blk k)
  · exact Or.inr ⟨k', hk, by rw [x_block_flatten, h']⟩

end exk

/-- A `forN` sweep by an invariant, each iteration running on or stopping at a trap `T` allows. -/
theorem forLoop_invK {body : CSubset.Store → Except Err (CSubset.Store × Outcome)} {x : Ident} {N : Nat}
    (I : Nat → CSubset.Store → Prop) (T : Nat → Prop)
    (hstep : ∀ i σ, i < N → I i σ →
      (∃ σ₁, body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .ok (σ₁, .normal) ∧ I (i + 1) σ₁) ∨
        ∃ k, T k ∧ body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .error (.trap k)) :
    ∀ rem i σ, i + rem = N → I i σ →
      (∃ σN, I N σN ∧ forLoop body x i rem σ = .ok (σN.setLocal x (.u32 (UInt32.ofNat N)), .normal)) ∨
        ∃ k, T k ∧ forLoop body x i rem σ = .error (.trap k)
  | 0, i, σ, he, h => .inl ⟨σ, by simpa using he ▸ h, by simp at he; subst he; rfl⟩
  | rem + 1, i, σ, he, h => by
    rcases hstep i σ (by omega) h with ⟨σ₁, hb, h₁⟩ | ⟨k, hk, hb⟩
    · rcases forLoop_invK I T hstep rem (i + 1) σ₁ (by omega) h₁ with ⟨σN, hN, hl⟩ | ⟨k, hk, hl⟩
      · exact .inl ⟨σN, hN, by simp only [forLoop, hb, bind, Except.bind, hl]⟩
      · exact .inr ⟨k, hk, by simp only [forLoop, hb, bind, Except.bind, hl]⟩
    · exact .inr ⟨k, hk, by simp only [forLoop, hb, bind, Except.bind]⟩

/-- **A `forN` statement by an invariant**, as a step of a block that runs on or stops at a trap. -/
theorem exk_forN_inv {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {T : Nat → Prop} {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat} (hb : evalIndex σ bd = .ok n)
    (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      ExK prog c ss (σ.setLocal x (.u32 (UInt32.ofNat i))) (fun σ₁ o => o = .normal ∧ I (i + 1) σ₁) T)
    (h0 : I 0 σ) (k : ∀ σ', I n σ' → ExK prog c as (σ'.setLocal x (.u32 (UInt32.ofNat n))) Q T) :
    ExK prog c (.forN x bd (Stmt.block ss) :: as) σ Q T := by
  rcases forLoop_invK (body := execAt prog c (Stmt.block ss)) (x := x) (N := n) I T (fun i σ hi h => by
      rcases hstep i σ hi h with ⟨σ₁, o, hb', rfl, h₁⟩ | ⟨k, hk, hb'⟩
      · exact .inl ⟨σ₁, hb', h₁⟩
      · exact .inr ⟨k, hk, hb'⟩) n 0 σ (by omega) h0 with ⟨σN, hN, hl⟩ | ⟨k', hk, hl⟩
  · exact exk_cons (by rw [x_forN hb]; exact hl) (k σN hN)
  · exact exk_head hk (by rw [x_forN hb]; exact hl)

/-- Entering a function whose body runs to its end or to a named trap. -/
theorem callAt_exk {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {ss : List Stmt} {R : Mem → Option Value → Prop} {T : Nat → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr) (hb : fd.body = Stmt.block ss)
    (h : ExK prog (cl prog d) ss (m.toStore fr) (fun σ o => R σ.toMem (outV o)) T) :
    (∃ m' r, callAt prog d m f args = .ok (m', r) ∧ R m' r) ∨
      ∃ k, T k ∧ callAt prog d m f args = .error (.trap k) := by
  rcases h with h | ⟨k, hk, h1⟩
  · exact Or.inl (callAt_ex hlk hfr hb h)
  · exact Or.inr ⟨k, hk, by simp only [callAt, hlk, hfr, bind, Except.bind, execStmt_cl, hb, h1]⟩

/-! ## Unpacking `.seq`, arbitrary-body calls, and early-return `forN` -/

/-- Unpack a leading `.seq a b` inside `Stmt.block` into `a :: b :: as`. -/
theorem execAt_seq_cons {c : Cl} {a b : Stmt} {as : List Stmt} {σ : CSubset.Store} :
    execAt prog c (Stmt.block (.seq a b :: as)) σ =
    execAt prog c (Stmt.block (a :: b :: as)) σ := by
  rw [execAt_block_cons', execAt_block_cons', x_seq_assoc]
  simp only [execAt_seq', execAt_block_cons']

theorem ex_seq {c : Cl} {a b : Stmt} {as : List Stmt} {σ : CSubset.Store}
    {Q : CSubset.Store → Outcome → Prop}
    (hk : Ex prog c (a :: b :: as) σ Q) : Ex prog c (.seq a b :: as) σ Q := by
  obtain ⟨σ', o, hx, hpost⟩ := hk
  exact ⟨σ', o, by rw [execAt_seq_cons]; exact hx, hpost⟩

theorem exk_seq {c : Cl} {a b : Stmt} {as : List Stmt} {σ : CSubset.Store}
    {Q : CSubset.Store → Outcome → Prop} {T : Nat → Prop}
    (hk : ExK prog c (a :: b :: as) σ Q T) : ExK prog c (.seq a b :: as) σ Q T := by
  rcases hk with ⟨σ', o, hx, hpost⟩ | ⟨k, hT, hx⟩
  · exact Or.inl ⟨σ', o, by rw [execAt_seq_cons]; exact hx, hpost⟩
  · exact Or.inr ⟨k, hT, by rw [execAt_seq_cons]; exact hx⟩

/-- Entering a function with an arbitrary `fd.body` (not required to be `Stmt.block ss`). -/
theorem callAt_ex_stmt {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {R : Mem → Option Value → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (h : Ex prog (cl prog d) [fd.body] (m.toStore fr) (fun σ o => R σ.toMem (outV o))) :
    ∃ m' r, callAt prog d m f args = .ok (m', r) ∧ R m' r := by
  obtain ⟨σ', o, hx, hR⟩ := h
  have hx' : execAt prog (cl prog d) fd.body (m.toStore fr) = .ok (σ', o) := by
    simpa [Stmt.block, execAt_seq', x_seq_skip] using hx
  refine ⟨σ'.toMem, outV o, ?_, hR⟩
  simp only [callAt, hlk, hfr, bind, Except.bind, execStmt_cl, hx']
  cases o <;> rfl

/-- Entering a function with an arbitrary `fd.body` that runs to its end or a named trap. -/
theorem callAt_exk_stmt {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {R : Mem → Option Value → Prop} {T : Nat → Prop}
    (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (h : ExK prog (cl prog d) [fd.body] (m.toStore fr) (fun σ o => R σ.toMem (outV o)) T) :
    (∃ m' r, callAt prog d m f args = .ok (m', r) ∧ R m' r) ∨
      ∃ k, T k ∧ callAt prog d m f args = .error (.trap k) := by
  rcases h with h | ⟨k, hk, h1⟩
  · exact Or.inl (callAt_ex_stmt hlk hfr h)
  · have h1' : execAt prog (cl prog d) fd.body (m.toStore fr) = .error (.trap k) := by
      simpa [Stmt.block, execAt_seq', x_seq_skip] using h1
    exact Or.inr ⟨k, hk, by simp only [callAt, hlk, hfr, bind, Except.bind, execStmt_cl, h1']⟩

/-- Entering a read-only function with an arbitrary `fd.body` returning `some w`. -/
theorem callAt_val_stmt {d : Nat} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {w : Value} (hlk : lookupFun prog f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (h : Ex prog (cl prog d) [fd.body] (m.toStore fr) (fun σ o => σ.toMem = m ∧ outV o = some w)) :
    callAt prog d m f args = .ok (m, some w) := by
  obtain ⟨m', r, hc, rfl, rfl⟩ := callAt_ex_stmt (R := fun m' r => m' = m ∧ r = some w) hlk hfr h
  exact hc

/-- `forLoop` induction supporting early `return`. -/
theorem forLoop_inv_early {body : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {x : Ident} {N : Nat} (I : Nat → CSubset.Store → Prop)
    (Ret : CSubset.Store → Option Value → Prop)
    (hstep : ∀ i σ, i < N → I i σ →
      ∃ σ₁ o₁, body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .ok (σ₁, o₁) ∧
        match o₁ with
        | .normal => I (i + 1) σ₁
        | .ret v  => Ret σ₁ v) :
    ∀ rem i σ, i + rem = N → I i σ →
      ∃ σ' o', forLoop body x i rem σ = .ok (σ', o') ∧
        match o' with
        | .normal => ∃ σN, I N σN ∧ σ' = σN.setLocal x (.u32 (UInt32.ofNat N))
        | .ret v  => Ret σ' v
  | 0, i, σ, he, h => by
    have hi : i = N := by omega
    subst hi
    exact ⟨_, .normal, rfl, σ, h, rfl⟩
  | rem + 1, i, σ, he, h => by
    obtain ⟨σ₁, o₁, hb, h1⟩ := hstep i σ (by omega) h
    cases o₁ with
    | ret v =>
      exact ⟨σ₁, .ret v, by simp only [forLoop, hb, bind, Except.bind], h1⟩
    | normal =>
      obtain ⟨σ', o', hl, h2⟩ := forLoop_inv_early I Ret hstep rem (i + 1) σ₁ (by omega) h1
      exact ⟨σ', o', by simp only [forLoop, hb, bind, Except.bind, hl], h2⟩

/-- `forLoop` induction supporting early `return` and named traps `T`. -/
theorem forLoop_invK_early {body : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {x : Ident} {N : Nat} (I : Nat → CSubset.Store → Prop)
    (Ret : CSubset.Store → Option Value → Prop) (T : Nat → Prop)
    (hstep : ∀ i σ, i < N → I i σ →
      (∃ σ₁ o₁, body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .ok (σ₁, o₁) ∧
        match o₁ with
        | .normal => I (i + 1) σ₁
        | .ret v  => Ret σ₁ v) ∨
      ∃ k, T k ∧ body (σ.setLocal x (.u32 (UInt32.ofNat i))) = .error (.trap k)) :
    ∀ rem i σ, i + rem = N → I i σ →
      (∃ σ' o', forLoop body x i rem σ = .ok (σ', o') ∧
        match o' with
        | .normal => ∃ σN, I N σN ∧ σ' = σN.setLocal x (.u32 (UInt32.ofNat N))
        | .ret v  => Ret σ' v) ∨
      ∃ k, T k ∧ forLoop body x i rem σ = .error (.trap k)
  | 0, i, σ, he, h => by
    have hi : i = N := by omega
    subst hi
    exact .inl ⟨_, .normal, rfl, σ, h, rfl⟩
  | rem + 1, i, σ, he, h => by
    rcases hstep i σ (by omega) h with ⟨σ₁, o₁, hb, h1⟩ | ⟨k, hk, hb⟩
    · cases o₁ with
      | ret v =>
        exact .inl ⟨σ₁, .ret v, by simp only [forLoop, hb, bind, Except.bind], h1⟩
      | normal =>
        rcases forLoop_invK_early I Ret T hstep rem (i + 1) σ₁ (by omega) h1 with ⟨σ', o', hl, h2⟩ | ⟨k, hk, hl⟩
        · exact .inl ⟨σ', o', by simp only [forLoop, hb, bind, Except.bind, hl], h2⟩
        · exact .inr ⟨k, hk, by simp only [forLoop, hb, bind, Except.bind, hl]⟩
    · exact .inr ⟨k, hk, by simp only [forLoop, hb, bind, Except.bind]⟩

/-- A `forN` loop with arbitrary body `Stmt` and possible early `return`, for `Ex`. -/
theorem ex_forN_early {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {x : Ident} {bd : Index} {body : Stmt} {n : Nat} (hb : evalIndex σ bd = .ok n)
    (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      Ex prog c [body] (σ.setLocal x (.u32 (UInt32.ofNat i)))
        (fun σ₁ o => match o with | .normal => I (i + 1) σ₁ | .ret v => Q σ₁ (.ret v)))
    (h0 : I 0 σ) (k : ∀ σ', I n σ' → Ex prog c as (σ'.setLocal x (.u32 (UInt32.ofNat n))) Q) :
    Ex prog c (.forN x bd body :: as) σ Q := by
  obtain ⟨σ', o', hl, hres⟩ := forLoop_inv_early (body := execAt prog c body) (x := x) (N := n) I
    (fun σ₁ v => Q σ₁ (.ret v))
    (fun i σ hi hI => by
      obtain ⟨σ₁, o₁, hx, ho⟩ := hstep i σ hi hI
      exact ⟨σ₁, o₁, by simpa [Stmt.block, execAt_seq', x_seq_skip] using hx, ho⟩)
    n 0 σ (by omega) h0
  cases o' with
  | ret v => exact ex_forN_ret hb hl hres
  | normal =>
    obtain ⟨σN, hIN, rfl⟩ := hres
    exact ex_forN_normal hb hl (k σN hIN)

/-- A `forN` loop with arbitrary body `Stmt`, possible early `return`, and named traps `T`, for `ExK`. -/
theorem exk_forN_early {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {T : Nat → Prop} {x : Ident} {bd : Index} {body : Stmt} {n : Nat} (hb : evalIndex σ bd = .ok n)
    (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      ExK prog c [body] (σ.setLocal x (.u32 (UInt32.ofNat i)))
        (fun σ₁ o => match o with | .normal => I (i + 1) σ₁ | .ret v => Q σ₁ (.ret v)) T)
    (h0 : I 0 σ) (k : ∀ σ', I n σ' → ExK prog c as (σ'.setLocal x (.u32 (UInt32.ofNat n))) Q T) :
    ExK prog c (.forN x bd body :: as) σ Q T := by
  rcases forLoop_invK_early (body := execAt prog c body) (x := x) (N := n) I
    (fun σ₁ v => Q σ₁ (.ret v)) T
    (fun i σ hi hI => by
      rcases hstep i σ hi hI with ⟨σ₁, o₁, hx, ho⟩ | ⟨kt, hkt, hx⟩
      · exact .inl ⟨σ₁, o₁, by simpa [Stmt.block, execAt_seq', x_seq_skip] using hx, ho⟩
      · exact .inr ⟨kt, hkt, by simpa [Stmt.block, execAt_seq', x_seq_skip] using hx⟩)
    n 0 σ (by omega) h0 with ⟨σ', o', hl, hres⟩ | ⟨kt, hkt, hl⟩
  · cases o' with
    | ret v => exact Or.inl (ex_forN_ret hb hl hres)
    | normal =>
      obtain ⟨σN, hIN, rfl⟩ := hres
      exact exk_cons (by rw [x_forN hb]; exact hl) (k σN hIN)
  · exact exk_head hkt (by rw [x_forN hb]; exact hl)

end Amcc.Exec
