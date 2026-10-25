import Amcc.Containers.OrdList.Tree
import Amcc.Containers.OrdList.Template
import Amcc.Lens

/-!
# The tree functions, from AMCC's semantics

AMCC's evaluator, run on each tree function of the `OrdList` template (the
rotations, `ins_fix`, `place`, `transplant`, `min`, `del_fix`,
`tree_remove`, `find`), computes the functional model
(`Amcc/Containers/OrdList/Tree.lean`) on memory. The proofs are generic in
the layout `t` (with `Lens t`, its fields distinct) and the program `prog`
(which holds the layout's functions, `TreeNamesOk`).

Moved from the multi-asset exchange's `Store/C/TreeC.lean`. The exchange
proved it against its record heap; here the simulation state is stated on
memory directly (`Lens.St`): the nodes are read off the layout's fields of
the blocks, and a run changes only the tree's fields (`Lens.Writes`), which
replaces the record heap's "agrees off the tree". The simulation proofs are
the exchange's, text unchanged but for names.

## The simulation theorems

For each function, from `L.St rh0 m H` and the model returning `some`, the
call succeeds, returns what the model returns, and ends in `L.St rh0 m' H'`:
`rot_sim`, `transplant_sim`, `min_sim`, `find_sim` (any budget; `min` and
`find` leave memory unchanged), `place_sim`, `insFix_sim` (budget `≥ 1`),
`delFix_sim` (`≥ 1`), `remove_sim` (`≥ 2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Amcc.Containers.OrdList.TreeC

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers.OrdList
open Amcc.Containers.Tree (Heap Node Fld kid Ctl loopN)
open Amcc.Containers (upd upd_same upd_other)

/-- A pointer: `NULL` or a heap block. -/
abbrev Ptr := Option Nat

/-- A pointer as a C value. -/
def encPtr : Ptr → Value
  | none => .null
  | some h => .ptr ⟨.blk h, []⟩

/-- The parent parameter's name. -/
abbrev DB : String := "db"

theorem bin_ne_encPtr_null (v : Ptr) : evalBin .ne (encPtr v) .null = .ok (.bool v.isSome) := by
  cases v <;> rfl

theorem bin_eq_encPtr_null (v : Ptr) : evalBin .eq (encPtr v) .null = .ok (.bool v.isNone) := by
  cases v <;> rfl

theorem ev_ne_null_ptr {m : Mem} {loc : Env} {x : Ident} {v : Ptr} (hx : loc.get? x = some (encPtr v))
    (t : Ty) : evalExpr (m.toStore loc) (.bin .ne (.rd (.var x)) (.null t)) = .ok (.bool v.isSome) := by
  rw [ev_ne_null hx t, bin_ne_encPtr_null]

theorem ev_eq_null_ptr {m : Mem} {loc : Env} {x : Ident} {v : Ptr} (hx : loc.get? x = some (encPtr v))
    (t : Ty) : evalExpr (m.toStore loc) (.bin .eq (.rd (.var x)) (.null t)) = .ok (.bool v.isNone) := by
  rw [ev_eq_null hx t, bin_eq_encPtr_null]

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

/-! ## Pointers -/

theorem bin_eq_encPtr (a b : Ptr) : evalBin .eq (encPtr a) (encPtr b) = .ok (.bool (decide (a = b))) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  by_cases h : a = b
  · subst h; simp [encPtr, evalBin]
  · simp [encPtr, evalBin, h]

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

/-! ## A tree's lens on memory

The node a block holds is read off the layout's five tree fields of the
block (`node`): a `uint64_t` key, three pointers (`NULL` or a block's root),
a colour; a block without them holds no node. The simulation state
`L.St rh0 m H` says that memory `m` holds the model heap `H`: its nodes are
`node t m`, the parent block `rh0.db` holds its root and its size, and from
`rh0.m0` only the tree's fields (links, colour, root) changed. A tree
function never writes the size. -/

/-- The C field of a link. -/
def fname (t : Layout) : Fld → String
  | .left => t.left
  | .right => t.right
  | .parent => t.parent

theorem kid_fname (t : Layout) (b : Bool) : t.kid b = fname t (kid b) := by cases b <;> rfl

/-- A pointer field's value. -/
def decPtr : Option Value → Option Ptr
  | some .null => some none
  | some (.ptr ⟨.blk b, []⟩) => some (some b)
  | _ => none

@[simp] theorem decPtr_encPtr (v : Ptr) : decPtr (some (encPtr v)) = some v := by cases v <;> rfl

/-- The node block `a` holds: its five tree fields, if all there with the
right shapes. -/
def node (t : Layout) (m : Mem) (a : Nat) : Option (Node Nat) :=
  match rdB m a t.key, decPtr (rdB m a t.left), decPtr (rdB m a t.right),
      decPtr (rdB m a t.parent), rdB m a t.red with
  | some (.u64 k), some l, some r, some pa, some (.bool b) => some ⟨k.toNat, l, r, pa, b⟩
  | _, _, _, _, _ => none

/-- Where a tree's simulation starts: the parent block, and the memory
before the call. -/
structure Base where
  db : Nat
  m0 : Mem

/-- What a tree function writes: the links and colour of any block, and the
root. -/
def treeFp (t : Layout) : Fp :=
  Fp.fields (fun _ => True) (fun f => f = t.left ∨ f = t.right ∨ f = t.parent ∨ f = t.red ∨ f = t.root)

/-- **A usable tree layout**: the five node fields are distinct, and the
root and size are none of them, nor each other. -/
structure Lens (t : Layout) : Prop where
  kl : t.key ≠ t.left
  kr : t.key ≠ t.right
  kp : t.key ≠ t.parent
  kd : t.key ≠ t.red
  lr : t.left ≠ t.right
  lp : t.left ≠ t.parent
  ld : t.left ≠ t.red
  rp : t.right ≠ t.parent
  rd : t.right ≠ t.red
  pd : t.parent ≠ t.red
  root_node : t.root ∉ [t.key, t.left, t.right, t.parent, t.red]
  cnt_node : t.cnt ∉ [t.key, t.left, t.right, t.parent, t.red]
  root_cnt : t.root ≠ t.cnt

namespace Lens
variable {t : Layout} (L : Lens t)

/-- The size a simulation keeps: the parent's count before the call. -/
def cnt0 (_L : Lens t) (rh0 : Base) : Nat :=
  match rdB rh0.m0 rh0.db t.cnt with
  | some (.u32 c) => c.toNat
  | _ => 0

/-- **The simulation state.** Memory `m` holds the model heap `H`, and
differs from `rh0.m0` only in the tree's fields. -/
structure St (_L : Lens t) (rh0 : Base) (m : Mem) (H : Heap Nat) : Prop where
  nodes : H.nodes = node t m
  root : rdB m rh0.db t.root = some (encPtr H.root)
  cntRd : ∃ c : UInt32, rdB m rh0.db t.cnt = some (.u32 c) ∧ c.toNat = H.cnt
  cnt0 : rdB m rh0.db t.cnt = rdB rh0.m0 rh0.db t.cnt
  writes : Writes (treeFp t) rh0.m0 m
  /-- No block was added: a tree function writes fields only. -/
  dom : ∀ b, rh0.m0.hp.get? b = none → m.hp.get? b = none

variable {L} {rh0 : Base} {m : Mem} {H : Heap Nat}

theorem St.cnt (hs : L.St rh0 m H) : H.cnt = L.cnt0 rh0 := by
  obtain ⟨c, h1, h2⟩ := hs.cntRd
  unfold Lens.cnt0
  rw [← hs.cnt0, h1]
  exact h2.symm

theorem node_some {m : Mem} {a : Nat} {n : Node Nat} (h : node t m a = some n) :
    (∃ k : UInt64, rdB m a t.key = some (.u64 k) ∧ k.toNat = n.key) ∧
      rdB m a t.left = some (encPtr n.left) ∧ rdB m a t.right = some (encPtr n.right) ∧
      rdB m a t.parent = some (encPtr n.parent) ∧ rdB m a t.red = some (.bool n.red) := by
  unfold node at h
  split at h
  · rename_i k l r pa b hk hl hr hp hb
    cases h
    have dec : ∀ {o : Option Value} {v : Ptr}, decPtr o = some v → o = some (encPtr v) := by
      intro o v hd
      match o, hd with
      | some .null, hd => cases hd; rfl
      | some (.ptr ⟨.blk b, []⟩), hd => cases hd; rfl
    exact ⟨⟨k, hk, rfl⟩, dec hl, dec hr, dec hp, hb⟩
  · cases h

theorem St.rd (hs : L.St rh0 m H) {f : Fld} {p w : Ptr} (h : H.rd p f = some w) :
    ∃ a, p = some a ∧ rdB m a (fname t f) = some (encPtr w) := by
  cases p with
  | none => simp [Heap.rd, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rd, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rd, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      rw [hs.nodes] at hn
      obtain ⟨-, h1, h2, h3, -⟩ := node_some hn
      exact ⟨a, rfl, by cases f <;> simp only [fname] <;> assumption⟩

theorem St.rdRed (hs : L.St rh0 m H) {p : Ptr} {b : Bool} (h : H.rdRed p = some b) :
    ∃ a, p = some a ∧ rdB m a t.red = some (.bool b) := by
  cases p with
  | none => simp [Heap.rdRed, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rdRed, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rdRed, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      rw [hs.nodes] at hn
      exact ⟨a, rfl, (node_some hn).2.2.2.2⟩

theorem St.rdKey (hs : L.St rh0 m H) {p : Ptr} {k : Nat} (h : H.rdKey p = some k) :
    ∃ a k64, p = some a ∧ rdB m a t.key = some (.u64 k64) ∧ k64.toNat = k := by
  cases p with
  | none => simp [Heap.rdKey, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rdKey, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rdKey, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      rw [hs.nodes] at hn
      obtain ⟨⟨k64, h1, h2⟩, -⟩ := node_some hn
      exact ⟨a, k64, rfl, h1, h2⟩

theorem wrB_none {m : Mem} {a b : Nat} {f : Ident} {w : Value} (h : m.hp.get? a = none) :
    (wrB m b f w).hp.get? a = none := by
  show (m.hp.set b _).get? a = none
  by_cases e : a = b
  · subst e; rw [Heap.get?_set_self, h]; rfl
  · rw [Heap.get?_set_ne _ e]; exact h

/-- Writing one of the node fields `g` other than `f` keeps field `f`. -/
theorem rdB_wrB_other {m : Mem} {a b : Nat} {f g : Ident} (h : f ≠ g) (w : Value) :
    rdB (wrB m a g w) b f = rdB m b f := rdB_wrB_ne_fld m a b h w

theorem node_wr (L : Lens t) {m : Mem} {a : Nat} {n : Node Nat} (f : Fld) (v : Ptr)
    (hn : node t m a = some n) :
    node t (wrB m a (fname t f) (encPtr v)) = upd (node t m) a (some (n.set f v)) := by
  obtain ⟨⟨k, hk, hkn⟩, hl, hr, hp, hb⟩ := node_some hn
  funext b
  by_cases e : b = a
  · subst e
    rw [upd_same]
    cases f <;> simp only [node, fname, rdB_wrB, hk, hl, hr, hp, hb, L.kl, L.kr, L.kp, L.kd, L.lr, L.lp,
      L.ld, L.rp, L.rd, L.pd, L.lr.symm, L.lp.symm, L.ld.symm, L.rp.symm, L.rd.symm, L.pd.symm,
      L.kl.symm, L.kr.symm, L.kp.symm, L.kd.symm, Option.isSome_some, and_self, true_and, false_and,
      and_false, if_true, if_false, decPtr_encPtr, Node.set, hkn]
  · rw [upd_other _ _ e]
    simp only [node, rdB_wrB, e, false_and, if_false]

theorem node_wrRed (L : Lens t) {m : Mem} {a : Nat} {n : Node Nat} (b : Bool)
    (hn : node t m a = some n) :
    node t (wrB m a t.red (.bool b)) = upd (node t m) a (some { n with red := b }) := by
  obtain ⟨⟨k, hk, hkn⟩, hl, hr, hp, hb⟩ := node_some hn
  funext c
  by_cases e : c = a
  · subst e
    rw [upd_same]
    simp only [node, rdB_wrB, hk, hl, hr, hp, hb, L.kd, L.ld, L.rd, L.pd, L.kd.symm, L.ld.symm, L.rd.symm, L.pd.symm,
      Option.isSome_some, and_self, true_and, false_and, and_false, if_true, if_false,
      decPtr_encPtr, hkn]
  · rw [upd_other _ _ e]
    simp only [node, rdB_wrB, e, false_and, if_false]

theorem node_root (L : Lens t) (m : Mem) (db : Nat) (w : Value) :
    node t (wrB m db t.root w) = node t m := by
  have h := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  funext c
  simp only [node, rdB_wrB_other (Ne.symm h1), rdB_wrB_other (Ne.symm h2), rdB_wrB_other (Ne.symm h3),
    rdB_wrB_other (Ne.symm h4), rdB_wrB_other (Ne.symm h5)]

theorem cnt_ne_link (L : Lens t) (f : Fld) : t.cnt ≠ fname t f := by
  have h := L.cnt_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  cases f
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem root_ne_link (L : Lens t) (f : Fld) : t.root ≠ fname t f := by
  have h := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  cases f
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem cnt_ne_red (L : Lens t) : t.cnt ≠ t.red := by
  have h := L.cnt_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.2

theorem root_ne_red (L : Lens t) : t.root ≠ t.red := by
  have h := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.2

theorem St.wr (hs : L.St rh0 m H) {f : Fld} {p v : Ptr} {H' : Heap Nat} (h : H.wr p f v = some H') :
    ∃ a, p = some a ∧ (∃ w0, rdB m a (fname t f) = some w0) ∧
      L.St rh0 (wrB m a (fname t f) (encPtr v)) H' := by
  cases p with
  | none => simp [Heap.wr, Heap.modify] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.wr, Heap.modify, hn] at h
    | some n =>
      simp only [Heap.wr, Heap.modify, hn, Option.some.injEq] at h
      subst h
      have hn' := hn
      rw [hs.nodes] at hn'
      obtain ⟨-, hl, hr, hp, -⟩ := node_some hn'
      refine ⟨a, rfl, ⟨encPtr (n.get f), by cases f <;> simp only [fname, Node.get] <;> assumption⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show upd H.nodes a (some (n.set f v)) = _
        rw [L.node_wr f v hn', hs.nodes]
      · rw [rdB_wrB_other (L.root_ne_link f)]; exact hs.root
      · rw [rdB_wrB_other (L.cnt_ne_link f)]; exact hs.cntRd
      · rw [rdB_wrB_other (L.cnt_ne_link f)]; exact hs.cnt0
      · exact hs.writes.wrB ⟨trivial, by cases f <;> simp [fname]⟩ _
      · exact fun b hb => wrB_none (hs.dom b hb)

theorem St.wrRed (hs : L.St rh0 m H) {p : Ptr} {b : Bool} {H' : Heap Nat} (h : H.wrRed p b = some H') :
    ∃ a, p = some a ∧ (∃ w0, rdB m a t.red = some w0) ∧
      L.St rh0 (wrB m a t.red (.bool b)) H' := by
  cases p with
  | none => simp [Heap.wrRed, Heap.modify] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.wrRed, Heap.modify, hn] at h
    | some n =>
      simp only [Heap.wrRed, Heap.modify, hn, Option.some.injEq] at h
      subst h
      have hn' := hn
      rw [hs.nodes] at hn'
      obtain ⟨-, -, -, -, hb⟩ := node_some hn'
      refine ⟨a, rfl, ⟨_, hb⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show upd H.nodes a (some { n with red := b }) = _
        rw [L.node_wrRed b hn', hs.nodes]
      · rw [rdB_wrB_other L.root_ne_red]; exact hs.root
      · rw [rdB_wrB_other L.cnt_ne_red]; exact hs.cntRd
      · rw [rdB_wrB_other L.cnt_ne_red]; exact hs.cnt0
      · exact hs.writes.wrB ⟨trivial, by simp⟩ _
      · exact fun b hb => wrB_none (hs.dom b hb)

theorem St.setRoot (hs : L.St rh0 m H) (v : Ptr) :
    (∃ w0, rdB m rh0.db t.root = some w0) ∧
      L.St rh0 (wrB m rh0.db t.root (encPtr v)) (H.setRoot v) := by
  refine ⟨⟨_, hs.root⟩, ⟨?_, rdB_wrB_self hs.root _, ?_, ?_, ?_, fun b hb => wrB_none (hs.dom b hb)⟩⟩
  · show H.nodes = _; rw [L.node_root, hs.nodes]
  · rw [rdB_wrB_other (Ne.symm L.root_cnt)]; exact hs.cntRd
  · rw [rdB_wrB_other (Ne.symm L.root_cnt)]; exact hs.cnt0
  · exact hs.writes.wrB ⟨trivial, by simp⟩ _

theorem St.rdRoot (hs : L.St rh0 m H) : rdB m rh0.db t.root = some (encPtr H.root) := hs.root

theorem St.rdCnt (hs : L.St rh0 m H) :
    ∃ c : UInt32, rdB m rh0.db t.cnt = some (.u32 c) ∧ c.toNat = H.cnt := hs.cntRd

/-- A simulation starts from any memory whose parent block holds an encoded
root and a count. -/
theorem St.init (L : Lens t) {db : Nat} {m : Mem} {r : Ptr} {c : UInt32}
    (hr : rdB m db t.root = some (encPtr r)) (hc : rdB m db t.cnt = some (.u32 c)) :
    L.St ⟨db, m⟩ m ⟨node t m, r, c.toNat⟩ :=
  ⟨rfl, hr, ⟨c, hc, rfl⟩, rfl, Writes.refl _ m, fun _ h => h⟩

end Lens

/-! ## Symbolic execution steps against the lens -/

section steps
variable {t : Layout} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Nat}

theorem ev_rv {x : Ident} {v : Value} (hx : loc.get? x = some v) :
    evalExpr (m.toStore loc) (rv x) = .ok v := ev_var hx

theorem ev_isNull {x : Ident} {p : Ptr} (hx : loc.get? x = some (encPtr p)) :
    evalExpr (m.toStore loc) (t.isNull x) = .ok (.bool (decide (p = none))) := by
  show evalExpr _ (.bin .eq (.rd (.var x)) (.null _)) = _
  rw [ev_eq_null_ptr hx]
  cases p <;> rfl

theorem ev_notNull {x : Ident} {p : Ptr} (hx : loc.get? x = some (encPtr p)) :
    evalExpr (m.toStore loc) (t.notNull x) = .ok (.bool (decide (p ≠ none))) := by
  show evalExpr _ (.bin .ne (.rd (.var x)) (.null _)) = _
  rw [ev_ne_null_ptr hx]
  cases p <;> rfl

theorem ev_peq {x y : Ident} {p q : Ptr} (hx : loc.get? x = some (encPtr p))
    (hy : loc.get? y = some (encPtr q)) :
    evalExpr (m.toStore loc) (Layout.eq (rv x) (rv y)) = .ok (.bool (decide (p = q))) := by
  show evalExpr _ (.bin .eq (.rd (.var x)) (.rd (.var y))) = _
  rw [ev_bin (by decide) (by decide) (ev_var hx) (ev_var hy), bin_eq_encPtr]

theorem ev_red (hs : L.St rh0 m H) {x : Ident} {p : Ptr} {b : Bool}
    (hx : loc.get? x = some (encPtr p)) (h : H.rdRed p = some b) :
    evalExpr (m.toStore loc) (.rd (.fld (.deref x) t.red)) = .ok (.bool b) := by
  obtain ⟨a, rfl, hr⟩ := hs.rdRed h
  exact ev_pf hx hr

theorem ev_key (hs : L.St rh0 m H) {x : Ident} {p : Ptr} {k : Nat}
    (hx : loc.get? x = some (encPtr p)) (h : H.rdKey p = some k) :
    ∃ k64 : UInt64, evalExpr (m.toStore loc) (.rd (.fld (.deref x) t.key)) = .ok (.u64 k64) ∧
      k64.toNat = k := by
  obtain ⟨a, k64, rfl, hr, hk⟩ := hs.rdKey h
  exact ⟨k64, ev_pf hx hr, hk⟩

theorem ev_root (hs : L.St rh0 m H)
    (hd : loc.get? DB = some (.ptr ⟨.blk rh0.db, []⟩) := by db_rfl) :
    evalExpr (m.toStore loc) (.rd t.tRoot) = .ok (encPtr H.root) := by
  exact ev_g hs.rdRoot hd

/-- `cnt + 1` in `u32`, exact below the wrap. -/
theorem ev_bound (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32)
    (hd : loc.get? DB = some (.ptr ⟨.blk rh0.db, []⟩) := by db_rfl) :
    ∃ c : UInt32, evalExpr (m.toStore loc) (.bin .add (.rd t.tCnt) (Layout.lu32 1)) = .ok (.u32 c) ∧
      c.toNat = H.cnt + 1 := by
  obtain ⟨c, hrd, hct⟩ := hs.rdCnt
  refine ⟨c + 1, ?_, ?_⟩
  · exact ev_bin_ok (by decide) (by decide) (ev_g hrd hd) (ev_lit_u32 _) rfl
  · rw [u32_add_toNat (by simp; omega)]; simp [hct]

theorem s_var {x : Ident} {e : Expr} {w : Value} (hx : (loc.get? x).isSome)
    (he : evalExpr (m.toStore loc) e = .ok w) (k : Ex prog c as (m.toStore (loc.set x w)) Q) :
    Ex prog c (.assign (.var x) e :: as) (m.toStore loc) Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_set_var hv0 he) k

/-- `x = y->f;` for a link `f`. -/
theorem s_ld (f : Fld) (hs : L.St rh0 m H) {x y : Ident} {p w : Ptr}
    (hy : loc.get? y = some (encPtr p)) (hx : (loc.get? x).isSome) (h : H.rd p f = some w)
    (k : Ex prog c as (m.toStore (loc.set x (encPtr w))) Q) :
    Ex prog c (.assign (.var x) (.rd (.fld (.deref y) (fname t f))) :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, hrd⟩ := hs.rd h
  exact s_var hx (ev_pf hy hrd) k

/-- `x = y->red;` -/
theorem s_ldRed (hs : L.St rh0 m H) {x y : Ident} {p : Ptr} {b : Bool}
    (hy : loc.get? y = some (encPtr p)) (hx : (loc.get? x).isSome) (h : H.rdRed p = some b)
    (k : Ex prog c as (m.toStore (loc.set x (.bool b))) Q) :
    Ex prog c (.assign (.var x) (.rd (.fld (.deref y) t.red)) :: as) (m.toStore loc) Q :=
  s_var hx (ev_red hs hy h) k

/-- `y->f = e;` for a link `f`. -/
theorem s_wr (f : Fld) (hs : L.St rh0 m H) {y : Ident} {p v : Ptr} {e : Expr} {H' : Heap Nat}
    (hy : loc.get? y = some (encPtr p)) (he : evalExpr (m.toStore loc) e = .ok (encPtr v))
    (h : H.wr p f v = some H') (k : ∀ m', L.St rh0 m' H' → Ex prog c as (m'.toStore loc) Q) :
    Ex prog c (.assign (.fld (.deref y) (fname t f)) e :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, ⟨w0, hw0⟩, hs'⟩ := hs.wr h
  exact ex_cons (x_set_pf hy hw0 he) (k _ hs')

/-- `y->red = e;` -/
theorem s_wrRed (hs : L.St rh0 m H) {y : Ident} {p : Ptr} {b : Bool} {e : Expr} {H' : Heap Nat}
    (hy : loc.get? y = some (encPtr p)) (he : evalExpr (m.toStore loc) e = .ok (.bool b))
    (h : H.wrRed p b = some H') (k : ∀ m', L.St rh0 m' H' → Ex prog c as (m'.toStore loc) Q) :
    Ex prog c (.assign (.fld (.deref y) t.red) e :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, ⟨w0, hw0⟩, hs'⟩ := hs.wrRed h
  exact ex_cons (x_set_pf hy hw0 he) (k _ hs')

/-- `root = e;` -/
theorem s_setRoot (hs : L.St rh0 m H) {e : Expr} {v : Ptr}
    (he : evalExpr (m.toStore loc) e = .ok (encPtr v))
    (k : ∀ m', L.St rh0 m' (H.setRoot v) → Ex prog c as (m'.toStore loc) Q)
    (hd : loc.get? DB = some (.ptr ⟨.blk rh0.db, []⟩) := by db_rfl) :
    Ex prog c (.assign t.tRoot e :: as) (m.toStore loc) Q := by
  obtain ⟨⟨w0, hw0⟩, hs'⟩ := hs.setRoot v
  exact ex_cons (x_set_g hw0 he hd) (k _ hs')

/-- A join point that keeps the frame: the statement only writes memory. -/
theorem ex_joinSt {a : Stmt} {Hj : Heap Nat}
    (h : Ex prog c [a] (m.toStore loc) (fun σ' o => o = .normal ∧ σ'.loc = loc ∧ L.St rh0 σ'.toMem Hj))
    (k : ∀ m', L.St rh0 m' Hj → Ex prog c as (m'.toStore loc) Q) : Ex prog c (a :: as) (m.toStore loc) Q :=
  ex_join (P := fun m' loc' => loc' = loc ∧ L.St rh0 m' Hj)
    (by obtain ⟨σ', o, h1, h2, h3, h4⟩ := h; exact ⟨σ', o, h1, h2, h3, h4⟩)
    (fun m' loc' ⟨hl, hs⟩ => hl ▸ k m' hs)

/-- `b = false; if (x != NULL) b = x->red;` (`Layout.redOf`, also written
out in `ins_fix`). -/
theorem s_redOf (hs : L.St rh0 m H) {b x : Ident} {p : Ptr} {β : Bool} {τ : Ty} (hne : x ≠ b)
    (hx : loc.get? x = some (encPtr p)) (hb : (loc.get? b).isSome) (h : H.redOf p = some β)
    (k : Ex prog c as (m.toStore (loc.set b (.bool β))) Q) :
    Ex prog c (.assign (.var b) (.lit (.bool false)) ::
      Stmt.when (.bin .ne (.rd (.var x)) (.null τ))
        (Stmt.block [.assign (.var b) (.rd (.fld (.deref x) t.red))]) :: as) (m.toStore loc) Q := by
  refine s_var hb (ev_lit_bool false) ?_
  have hx' : (loc.set b (.bool false)).get? x = some (encPtr p) := by
    rw [Env.get?_set_ne _ hne, hx]
  refine ex_when (ev_ne_null_ptr hx' τ) ?_
  cases p with
  | none =>
    simp only [Tree.Heap.redOf, if_true] at h
    cases h
    simpa using k
  | some a =>
    simp only [Tree.Heap.redOf, reduceCtorEq, if_false] at h
    simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
    refine s_ldRed hs hx' (get?_set_isSome hb) h ?_
    rwa [Env.set_set]

end steps

/-! ## Conditionals on pointers and booleans -/

section conds
variable {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem} {loc : Env}

theorem ex_ifNull {x : Ident} {p : Ptr} {τ : Ty} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hn : p = none → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hs : ∀ a, p = some a → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .eq (.rd (.var x)) (.null τ)) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_eq_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_ifSome {x : Ident} {p : Ptr} {τ : Ty} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hs : ∀ a, p = some a → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hn : p = none → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .ne (.rd (.var x)) (.null τ)) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_ne_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_whenNull {x : Ident} {p : Ptr} {τ : Ty} {ss : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hn : p = none → Ex prog c (ss ++ as) (m.toStore loc) Q)
    (hs : ∀ a, p = some a → Ex prog c as (m.toStore loc) Q) :
    Ex prog c (Stmt.when (.bin .eq (.rd (.var x)) (.null τ)) (Stmt.block ss) :: as) (m.toStore loc) Q := by
  refine ex_when (ev_eq_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_whenSome {x : Ident} {p : Ptr} {τ : Ty} {ss : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hs : ∀ a, p = some a → Ex prog c (ss ++ as) (m.toStore loc) Q)
    (hn : p = none → Ex prog c as (m.toStore loc) Q) :
    Ex prog c (Stmt.when (.bin .ne (.rd (.var x)) (.null τ)) (Stmt.block ss) :: as) (m.toStore loc) Q := by
  refine ex_when (ev_ne_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_ifEq {x y : Ident} {p q : Ptr} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p)) (hy : loc.get? y = some (encPtr q))
    (ht : p = q → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hf : p ≠ q → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .eq (.rd (.var x)) (.rd (.var y))) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_bin (by decide) (by decide) (ev_var hx) (ev_var hy) |>.trans (bin_eq_encPtr p q)) ?_
  by_cases h : p = q
  · simp only [h, decide_true, if_true]; exact ht h
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact hf h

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

end conds

/-- Unfold a data-layer function body to raw statements. -/
macro "unfold_body" : tactic =>
  `(tactic| simp only [Layout.fnD, Layout.dbA, Layout.parVar, ld, Layout.set, Layout.rd, Layout.var,
    Layout.pf, rv, Layout.when, Layout.ifte, Layout.blk, Layout.eq, Layout.ne, Layout.notE, Layout.lb,
    callS, callTo, Layout.isNull, Layout.notNull, Layout.nul, Layout.redOf, Layout.tRoot, Layout.tCnt,
    Layout.g, Layout.lu32, kid_fname, List.cons_append, List.nil_append, List.append_assoc])

/-! ## Rotations and transplant -/

section relink
variable {t : Layout} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Nat}

/-- The parent-slot update shared by `rot` and `transplant` (`relinkF`). -/
theorem s_relink (hs : L.St rh0 m H) {p u v : Ident} {pp uu vv : Ptr} {τ : Ty} {H' : Heap Nat}
    (hp : loc.get? p = some (encPtr pp)) (hu : loc.get? u = some (encPtr uu))
    (hv : loc.get? v = some (encPtr vv)) (hpl : (loc.get? "pl").isSome)
    (hpp : p ≠ "pl") (hpu : u ≠ "pl") (hpv : v ≠ "pl")
    (h : Tree.relinkF H pp uu vv = some H')
    (k : ∀ m' loc', L.St rh0 m' H' → (∀ y, y ≠ "pl" → loc'.get? y = loc.get? y) →
      Ex prog c as (m'.toStore loc') Q)
    (hdb : loc.get? DB = some (.ptr ⟨.blk rh0.db, []⟩) := by db_rfl) :
    Ex prog c (.cond (.bin .eq (.rd (.var p)) (.null τ))
      (Stmt.block [.assign t.tRoot (.rd (.var v))])
      (Stmt.block [.assign (.var "pl") (.rd (.fld (.deref p) t.left)),
        .cond (.bin .eq (.rd (.var "pl")) (.rd (.var u)))
          (Stmt.block [.assign (.fld (.deref p) t.left) (.rd (.var v))])
          (Stmt.block [.assign (.fld (.deref p) t.right) (.rd (.var v))])]) :: as)
      (m.toStore loc) Q := by
  refine ex_ifNull hp (fun hn => ?_) (fun a ha => ?_)
  · subst hn
    simp only [Tree.relinkF, if_true, pure, Option.some.injEq] at h
    subst h
    exact s_setRoot hs (ev_var hv) (fun m1 hs1 => k m1 loc hs1 (fun _ _ => rfl)) hdb
  · subst ha
    simp only [Tree.relinkF, reduceCtorEq, if_false] at h
    obtain ⟨pl, hpl', h⟩ := bind_some h
    refine s_ld (f := .left) hs hp hpl hpl' ?_
    have hag : ∀ y, y ≠ "pl" → (loc.set "pl" (encPtr pl)).get? y = loc.get? y :=
      fun y hy => Env.get?_set_ne _ hy _
    have hpl2 : (loc.set "pl" (encPtr pl)).get? "pl" = some (encPtr pl) := by
      rw [Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hpl
      rw [hw]; rfl
    refine ex_ifEq hpl2 (by rw [hag u hpu, hu]) (fun he => ?_) (fun he => ?_)
    · rw [if_pos he] at h
      exact s_wr (f := .left) hs (by rw [hag p hpp, hp]) (ev_var (by rw [hag v hpv, hv])) h
        fun m1 hs1 => k m1 _ hs1 hag
    · rw [if_neg he] at h
      exact s_wr (f := .right) hs (by rw [hag p hpp, hp]) (ev_var (by rw [hag v hpv, hv])) h
        fun m1 hs1 => k m1 _ hs1 hag

end relink

/-- The functions of tree `t` resolve to their definitions in the data
layer (`ws`: whether `place` returns the successor). -/
def TreeNamesOk (prog : Program) (t : Layout) (ws : Bool) : Prop :=
  ∀ fd ∈ t.funs ws, lookupFun prog fd.name = .ok fd

section funs
variable {t : Layout} (L : Lens t) {ws : Bool} (hok : TreeNamesOk prog t ws)
  {rh0 : Base} {m : Mem} {H H' : Heap Nat}

include hok in
theorem lk_rot (d : Bool) : lookupFun prog (t.rot d) = .ok (t.rotFn d) :=
  hok (t.rotFn d) (by cases d <;> simp [Layout.funs])

include hok in
theorem lk_insFix : lookupFun prog (t.f "ins_fix") = .ok t.insFixFn :=
  hok t.insFixFn (by simp [Layout.funs])

include hok in
theorem lk_place : lookupFun prog (t.f "place") = .ok (t.placeFn ws) :=
  hok (t.placeFn ws) (by simp [Layout.funs])

include hok in
theorem lk_transplant : lookupFun prog (t.f "transplant") = .ok t.transplantFn :=
  hok t.transplantFn (by simp [Layout.funs])

include hok in
theorem lk_min : lookupFun prog (t.f "min") = .ok t.minFn :=
  hok t.minFn (by simp [Layout.funs])

include hok in
theorem lk_delFix : lookupFun prog (t.f "del_fix") = .ok t.delFixFn :=
  hok t.delFixFn (by simp [Layout.funs])

include hok in
theorem lk_remove : lookupFun prog (t.f "tree_remove") = .ok t.removeFn :=
  hok t.removeFn (by simp [Layout.funs])

include hok in
theorem lk_find : lookupFun prog (t.f "find") = .ok t.findFn :=
  hok t.findFn (by simp [Layout.funs])

/-- **`rot_left`/`rot_right`.** -/
theorem rot_sim (d : Bool) (hlk : lookupFun prog (t.rot d) = .ok (t.rotFn d)) {x : Ptr}
    (hs : L.St rh0 m H) (h : Tree.rotF d H x = some H') (dd : Nat) :
    ∃ m', callAt prog dd m (t.rot d) [encPtr (some rh0.db), encPtr x] = .ok (m', none) ∧ L.St rh0 m' H' := by
  refine callAt_none (fr := [(DB, encPtr (some rh0.db)), ("x", encPtr x), ("y", .null), ("b", .null), ("p", .null), ("pl", .null)])
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Tree.rotF] at h
  obtain ⟨y, hy, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hy ?_
  obtain ⟨b, hb, h⟩ := bind_some h
  refine s_ld (kid d) hs (by rfl) (by rfl) hb ?_
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wr (kid !d) hs (by rfl) (ev_var (by rfl)) h1 fun m1 hs1 => ?_
  simp only at h
  obtain ⟨H2, h2, h⟩ := ite_bind_some h
  refine ex_joinSt (L := L) (rh0 := rh0) (Hj := H2) ?_ (fun m2 hs2 => ?_)
  · refine ex_whenSome (by rfl) (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h2
      exact s_wr (f := .parent) hs1 (by rfl) (ev_var (by rfl)) h2 fun m' hs' => ex_nil ⟨rfl, rfl, hs'⟩
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h2
      subst h2
      exact ex_nil ⟨rfl, rfl, hs1⟩
  obtain ⟨p, hp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs2 (by rfl) (by rfl) hp ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_relink hs3 (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide) h4
    fun m4 loc4 hs4 hag => ?_
  obtain ⟨H5, h5, h⟩ := bind_some h
  refine s_wr (kid d) hs4 (by rw [hag _ (by decide)]; rfl) (ev_var (by rw [hag _ (by decide)]; rfl))
    h5 fun m5 hs5 => ?_
  refine s_wr (f := .parent) hs5 (by rw [hag _ (by decide)]; rfl)
    (ev_var (by rw [hag _ (by decide)]; rfl)) h fun m6 hs6 => ?_
  exact ex_nil ⟨rfl, hs6⟩

end funs

section bound
variable {t : Layout} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Nat}

/-- `bound = cnt + 1;` (`Layout.setBound`). -/
theorem s_setBound (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (hb : (loc.get? "bound").isSome)
    (k : ∀ n : UInt32, n.toNat = H.cnt + 1 → Ex prog c as (m.toStore (loc.set "bound" (.u32 n))) Q)
    (hd : loc.get? DB = some (.ptr ⟨.blk rh0.db, []⟩) := by db_rfl) :
    Ex prog c (t.setBound :: as) (m.toStore loc) Q := by
  obtain ⟨n, he, hn⟩ := ev_bound (loc := loc) hs hc hd
  exact s_var hb he (k n hn)

theorem u64_beq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

theorem u64_lt (a b : UInt64) : decide (a < b) = decide (a.toNat < b.toNat) := by
  simp [UInt64.lt_iff_toNat_lt]

end bound

section funs2
variable {t : Layout} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Nat}

/-- **`transplant`.** -/
theorem transplant_sim (hlk : lookupFun prog (t.f "transplant") = .ok t.transplantFn)
    {u v : Ptr} (hs : L.St rh0 m H) (h : Tree.transplantF H u v = some H') (dd : Nat) :
    ∃ m', callAt prog dd m (t.f "transplant") [encPtr (some rh0.db), encPtr u, encPtr v] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  refine callAt_none (fr := [(DB, encPtr (some rh0.db)), ("u", encPtr u), ("v", encPtr v), ("p", .null), ("pl", .null)])
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Tree.transplantF] at h
  obtain ⟨p, hp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs (by rfl) (by rfl) hp ?_
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_relink hs (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide) h1
    fun m1 loc1 hs1 hag => ?_
  refine ex_whenSome (by rw [hag _ (by decide)]; rfl) (fun a ha => ?_) (fun hn => ?_)
  · subst ha
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h
    exact s_wr (f := .parent) hs1 (by rw [hag _ (by decide)]; rfl)
      (ev_var (by rw [hag _ (by decide)]; rfl)) h fun m2 hs2 => ex_nil ⟨rfl, hs2⟩
  · subst hn
    simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h
    subst h
    exact ex_nil ⟨rfl, hs1⟩

/-- `min`'s frame. -/
def frMin (db x cur nx bd i : Value) : Env :=
  [(DB, db), ("x", x), ("cur", cur), ("nx", nx), ("bound", bd), ("i", i)]

/-- **`min`.** It reads only: the memory is unchanged. -/
theorem min_sim (hlk : lookupFun prog (t.f "min") = .ok t.minFn) {x r : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Tree.minF H x = some r) (dd : Nat) :
    callAt prog dd m (t.f "min") [encPtr (some rh0.db), encPtr x] = .ok (m, some (encPtr r)) := by
  refine callAt_val (fr := frMin (encPtr (some rh0.db)) (encPtr x) .null .null (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_var (by rfl) (ev_var (by rfl)) ?_
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Tree.minF, ← hn] at h
  refine ex_forN_sim (Tree.minBody H) (fun cur => some cur)
    (fun cur σ => ∃ nx bd i, σ = m.toStore (frMin (encPtr (some rh0.db)) (encPtr x) (encPtr cur) nx bd i))
    (fun r σ v => σ.toMem = m ∧ v = some (encPtr r))
    (evalIndex_var (by rfl)) (fun _ _ w ⟨nx, bd, _, e⟩ => ⟨nx, bd, w, by subst e; rfl⟩) ?_
    ⟨.null, .u32 n, .u32 0, rfl⟩ h (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) ?_
  · rintro cur _ cr ⟨nx0, bd, i, rfl⟩ hm
    rw [Tree.minBody] at hm
    obtain ⟨nx, hnx, hm⟩ := bind_some hm
    refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
    · subst ha
      simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
      subst hm
      exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, _, _, _, rfl⟩)
  · rintro cur _ hf ⟨nx, bd, i, rfl⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨rfl, rfl⟩

/-- `find`'s frame. -/
def frFind (db k cur bd i : Value) : Env := [(DB, db), ("k", k), ("cur", cur), ("bound", bd), ("i", i)]

/-- **`find`.** It reads only: the memory is unchanged. -/
theorem find_sim (hlk : lookupFun prog (t.f "find") = .ok t.findFn) {k : UInt64} {r : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Tree.findF H k.toNat = some r) (dd : Nat) :
    callAt prog dd m (t.f "find") [encPtr (some rh0.db), .u64 k] = .ok (m, some (encPtr r)) := by
  refine callAt_val (fr := frFind (encPtr (some rh0.db)) (.u64 k) .null (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_var (by rfl) (ev_root hs) ?_
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Tree.findF, ← hn] at h
  refine ex_forN_sim (Tree.findBody H k.toNat) (fun _ => some none)
    (fun cur σ => ∃ bd i, σ = m.toStore (frFind (encPtr (some rh0.db)) (.u64 k) (encPtr cur) bd i))
    (fun r σ v => σ.toMem = m ∧ v = some (encPtr r))
    (evalIndex_var (by rfl)) (fun _ _ w ⟨bd, _, e⟩ => ⟨bd, w, by subst e; rfl⟩) ?_
    ⟨.u32 n, .u32 0, rfl⟩ h (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) ?_
  · rintro cur _ cr ⟨bd, i, rfl⟩ hm
    rw [Tree.findBody] at hm
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩
    · subst ha
      simp only [reduceCtorEq, if_false] at hm
      obtain ⟨kc, hkc, hm⟩ := bind_some hm
      obtain ⟨kc64, hk1, hk2⟩ := ev_key (loc := frFind (encPtr (some rh0.db)) (.u64 k) (encPtr (some a)) bd i) hs
        (x := "cur") (by rfl) hkc
      refine ex_whenB (ev_bin_ok (by decide) (by decide) hk1 (ev_var (by rfl)) (bin_eq_u64 _ _))
        (fun he => ?_) (fun he => ?_)
      · rw [u64_beq, hk2, decide_eq_true_iff] at he
        subst he
        simp only [if_true, pure, Option.some.injEq] at hm
        subst hm
        exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
      · rw [u64_beq, hk2, decide_eq_false_iff_not] at he
        rw [if_neg he] at hm
        obtain ⟨kc', hkc', hm⟩ := bind_some hm
        rw [hkc, Option.some.injEq] at hkc'
        subst hkc'
        refine ex_ifB (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) hk1 (bin_lt_u64 _ _))
          (fun hl => ?_) (fun hl => ?_)
        · rw [u64_lt, hk2, decide_eq_true_iff] at hl
          rw [if_pos hl] at hm
          obtain ⟨c', hc', hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          exact s_ld (f := .left) hs (by rfl) (by rfl) hc' (ex_nil ⟨rfl, _, _, rfl⟩)
        · rw [u64_lt, hk2, decide_eq_false_iff_not] at hl
          rw [if_neg hl] at hm
          obtain ⟨c', hc', hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          exact s_ld (f := .right) hs (by rfl) (by rfl) hc' (ex_nil ⟨rfl, _, _, rfl⟩)
  · rintro cur _ hf ⟨bd, i, rfl⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, rfl⟩

end funs2

section place
variable {t : Layout} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Nat}

/-- `place`'s frame (`nb`: `succ` or `pred`). -/
def frPlace (ws : Bool) (db x cur nx nb bd i : Value) : Env :=
  [(DB, db), ("x", x), ("cur", cur), ("nx", nx), (if ws then "succ" else "pred", nb), ("bound", bd), ("i", i)]

/-- `place`'s descent: the loop and the return after it, for either
neighbour. -/
theorem place_loop (ws : Bool) {x : Ptr} {nb : Ptr} {H4 : Heap Nat} {m4 : Mem} {cur : Ptr}
    (hs4 : L.St rh0 m4 H4) (n : UInt32) (hn : n.toNat = H4.cnt + 1) (dd : Nat)
    (h : loopN (Tree.placeBody ws x) (fun s => some (s.1, s.2.2)) n.toNat (H4, cur, none) = some (H', nb)) :
    Ex prog (cl prog dd)
      [.forN "i" (.var "bound") (Stmt.block
        [.cond (.bin .lt (.rd (.fld (.deref "x") t.key)) (.rd (.fld (.deref "cur") t.key)))
          (Stmt.block ((if ws then [.assign (.var "succ") (.rd (.var "cur"))] else []) ++
            [.assign (.var "nx") (.rd (.fld (.deref "cur") t.left)),
             Stmt.when (.bin .eq (.rd (.var "nx")) (.null (.strct t.st)))
              (Stmt.block [.assign (.fld (.deref "cur") t.left) (.rd (.var "x")),
                .assign (.fld (.deref "x") t.parent) (.rd (.var "cur")),
                .ret (some (.rd (.var (if ws then "succ" else "pred"))))])]))
          (Stmt.block ((if ws then [] else [.assign (.var "pred") (.rd (.var "cur"))]) ++
            [.assign (.var "nx") (.rd (.fld (.deref "cur") t.right)),
             Stmt.when (.bin .eq (.rd (.var "nx")) (.null (.strct t.st)))
              (Stmt.block [.assign (.fld (.deref "cur") t.right) (.rd (.var "x")),
                .assign (.fld (.deref "x") t.parent) (.rd (.var "cur")),
                .ret (some (.rd (.var (if ws then "succ" else "pred"))))])])),
         .assign (.var "cur") (.rd (.var "nx"))]),
       .ret (some (.rd (.var (if ws then "succ" else "pred"))))]
      (m4.toStore (frPlace ws (encPtr (some rh0.db)) (encPtr x) (encPtr cur) .null .null (.u32 n) (.u32 0)))
      (fun σ o => ∃ v, outV o = some v ∧ v = encPtr nb ∧ L.St rh0 σ.toMem H') := by
  refine ex_forN_sim (Tree.placeBody ws x) (fun s => some (s.1, s.2.2))
    (fun s σ => ∃ m' nx bd i, σ = m'.toStore (frPlace ws (encPtr (some rh0.db)) (encPtr x) (encPtr s.2.1) nx (encPtr s.2.2) bd i) ∧
      L.St rh0 m' s.1)
    (fun r σ v => v = some (encPtr r.2) ∧ L.St rh0 σ.toMem r.1)
    (by cases ws <;> exact evalIndex_var (by rfl))
    (fun _ _ w ⟨m', nx, bd, _, e, hs⟩ => ⟨m', nx, bd, w, by subst e; cases ws <;> rfl, hs⟩) ?_
    ⟨m4, .null, .u32 n, .u32 0, rfl, hs4⟩ h (fun σ' v ⟨e1, e2⟩ => ⟨_, e1, rfl, e2⟩) ?_
  · rintro ⟨H, cur, nb⟩ _ cr ⟨m', nx0, bd, i, rfl, hs⟩ hm
    rw [Tree.placeBody] at hm
    obtain ⟨kx, hkx, hm⟩ := bind_some hm
    obtain ⟨kc, hkc, hm⟩ := bind_some hm
    obtain ⟨kx64, hx1, hx2⟩ := ev_key (loc := frPlace ws (encPtr (some rh0.db)) (encPtr x) (encPtr cur) nx0 (encPtr nb) bd i)
      hs (x := "x") (by rfl) hkx
    obtain ⟨kc64, hc1, hc2⟩ := ev_key (loc := frPlace ws (encPtr (some rh0.db)) (encPtr x) (encPtr cur) nx0 (encPtr nb) bd i)
      hs (x := "cur") (by rfl) hkc
    refine ex_ifB (ev_bin_ok (by decide) (by decide) hx1 hc1 (bin_lt_u64 _ _)) (fun hl => ?_)
      (fun hl => ?_)
    · rw [u64_lt, hx2, hc2, decide_eq_true_iff] at hl
      rw [if_pos hl] at hm
      dsimp only at hm
      obtain ⟨nx, hnx, hm⟩ := bind_some hm
      cases ws
      · simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .left) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
      · simp only [if_true, List.cons_append, List.nil_append]
        refine s_var (by rfl) (ev_var (by rfl)) ?_
        refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .left) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
    · rw [u64_lt, hx2, hc2, decide_eq_false_iff_not] at hl
      rw [if_neg hl] at hm
      dsimp only at hm
      obtain ⟨nx, hnx, hm⟩ := bind_some hm
      cases ws
      · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        refine s_var (by rfl) (ev_var (by rfl)) ?_
        refine s_ld (f := .right) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .right) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
      · simp only [if_true, List.nil_append]
        refine s_ld (f := .right) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .right) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
  · rintro ⟨H, cur, nb'⟩ _ hf ⟨m', nx, bd, i, rfl, hs⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ex_ret (x_ret_some (ev_var (by cases ws <;> rfl))) ⟨_, rfl, rfl, hs⟩

/-- **`place`.** -/
theorem place_sim (ws : Bool) (hlk : lookupFun prog (t.f "place") = .ok (t.placeFn ws))
    {x nb : Ptr} (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32)
    (h : Tree.placeF ws H x = some (H', nb)) (dd : Nat) :
    ∃ m', callAt prog dd m (t.f "place") [encPtr (some rh0.db), encPtr x] = .ok (m', some (encPtr nb)) ∧
      L.St rh0 m' H' := by
  refine callAt_some (P := fun m' v => v = encPtr nb ∧ L.St rh0 m' H') (args := [encPtr (some rh0.db), encPtr x])
    (fr := frPlace ws (encPtr (some rh0.db)) (encPtr x) .null .null .null (.u32 0) (.u32 0)) hlk (by cases ws <;> rfl) rfl ?_
    |> fun ⟨m', v, hcall, e, hs'⟩ => ⟨m', e ▸ hcall, hs'⟩
  unfold_body
  rw [Tree.placeF] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wr (f := .left) hs (by rfl) (ev_null _) h1 fun m1 hs1 => ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .right) hs1 (by rfl) (ev_null _) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_null _) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wrRed hs3 (by rfl) (ev_lit_bool _) h4 fun m4 hs4 => ?_
  dsimp only at h
  refine s_var (by rfl) (ev_root hs4) ?_
  refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · rw [hn] at h
    simp only [if_true, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine s_setRoot hs4 (ev_var (by rfl)) fun m5 hs5 => ?_
    exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, hs5⟩
  · rw [ha] at h
    simp only [reduceCtorEq, if_false] at h
    have hc4 : H4.cnt + 1 < 2 ^ 32 := by rw [hs4.cnt, ← hs.cnt]; exact hc
    refine s_setBound hs4 hc4 (by cases ws <;> rfl) fun n hn => ?_
    rw [← hn, ← ha] at h
    have := place_loop (prog := prog) L ws hs4 n hn dd h
    cases ws <;> exact this
end place

section insfix
variable {t : Layout} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Nat}

/-- `ins_fix`'s frame. -/
def frIns (db z p gp u pk gl ured bd i : Value) : Env :=
  [(DB, db), ("z", z), ("p", p), ("gp", gp), ("u", u), ("pk", pk), ("gl", gl), ("ured", ured), ("bound", bd),
   ("i", i)]

/-- `ins_fix`'s loop state in C. -/
def insRel (rh0 : Base) (s : Heap Nat × Ptr) (σ : CSubset.Store) : Prop :=
  ∃ m' p gp u pk gl ured bd i, σ = m'.toStore (frIns (encPtr (some rh0.db)) (encPtr s.2) p gp u pk gl ured bd i) ∧
    L.St rh0 m' s.1

/-- `ins_fix` returns nothing, in the model's heap. -/
def insQr (rh0 : Base) (r : Heap Nat) (σ : CSubset.Store) (v : Option Value) : Prop :=
  v = none ∧ L.St rh0 σ.toMem r

/-- The tail of an `ins_fix` hand (`insFixFinish`): recolour, rotate the
grandparent, return. -/
theorem s_insFixFinish (d : Bool) (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    {dd : Nat} {loc : Env} {p gp : Ptr} {Q : CSubset.Store → Outcome → Prop}
    {cr : Ctl (Heap Nat × Option Nat) (Heap Nat)}
    (hs : L.St rh0 m H) (hp : loc.get? "p" = some (encPtr p)) (hgp : loc.get? "gp" = some (encPtr gp))
    (h : Tree.insFixFinish d H p gp = some cr)
    (k : ∀ m' H'', cr = .ret H'' → L.St rh0 m' H'' → Q (m'.toStore loc) (.ret none))
    (hdb : loc.get? DB = some (encPtr (some rh0.db)) := by db_rfl) :
    Ex prog (cl prog (dd + 1))
      [.assign (.fld (.deref "p") t.red) (.lit (.bool false)),
       .assign (.fld (.deref "gp") t.red) (.lit (.bool true)),
       .call none (t.rot !d) [.rd (.var DB), .rd (.var "gp")], .ret none] (m.toStore loc) Q := by
  rw [Tree.insFixFinish] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  obtain ⟨H2, h2, h⟩ := bind_some h
  obtain ⟨H3, h3, h⟩ := bind_some h
  simp only [pure, Option.some.injEq] at h
  refine s_wrRed hs hp (ev_lit_bool _) h1 fun m1 hs1 => ?_
  refine s_wrRed hs1 hgp (ev_lit_bool _) h2 fun m2 hs2 => ?_
  obtain ⟨m3, hc3, hs3⟩ := rot_sim L (!d) (hrot _) hs2 h3 dd
  refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var hgp)) hc3 ?_
  exact ex_ret (x_ret_none _) (k m3 H3 h.symm hs3)

/-- One hand of `ins_fix`, `p` the `d`-hand child of `gp`. -/
theorem s_insFixHand (d : Bool) (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    {dd : Nat} {z p gp : Ptr} {u pk gl ured bd i : Value}
    {cr : Ctl (Heap Nat × Option Nat) (Heap Nat)}
    (hs : L.St rh0 m H) (h : Tree.insFixHand d H z p gp = some cr) :
    Ex prog (cl prog (dd + 1)) (t.insFixHand d ++ [])
      (m.toStore (frIns (encPtr (some rh0.db)) (encPtr z) (encPtr p) (encPtr gp) u pk gl ured bd i))
      (LoopPost (insRel L rh0) (insQr L rh0) cr) := by
  simp only [Layout.insFixHand, List.append_nil]
  unfold_body
  rw [Tree.insFixHand] at h
  obtain ⟨u', hu, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hu ?_
  obtain ⟨ur, hur, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hur ?_
  refine ex_ifB (ev_var (by rfl)) (fun hb => ?_) (fun hb => ?_)
  · subst hb
    simp only [if_true] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨H2, h2, h⟩ := bind_some h
    obtain ⟨H3, h3, h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at h
    subst h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
    refine s_wrRed hs2 (by rfl) (ev_lit_bool _) h3 fun m3 hs3 => ?_
    exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m3, _, _, _, _, _, _, _, _, rfl, hs3⟩)
  · subst hb
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨pk', hpk, h⟩ := bind_some h
    refine s_ld (kid !d) hs (by rfl) (by rfl) hpk ?_
    refine ex_whenB (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl))
      (bin_eq_encPtr z pk')) (fun he => ?_) (fun he => ?_)
    · rw [decide_eq_true_iff] at he
      rw [if_pos he] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      obtain ⟨p', hp', h⟩ := bind_some h
      refine s_var (by rfl) (ev_var (by rfl)) ?_
      obtain ⟨m1, hc1, hs1⟩ := rot_sim L d (hrot _) hs h1 dd
      refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc1 ?_
      refine s_ld (f := .parent) hs1 (by rfl) (by rfl) hp' ?_
      exact s_insFixFinish L d hrot hs1 (by rfl) (by rfl) h
        fun m' H'' e hs' => by subst e; exact ⟨_, rfl, rfl, hs'⟩
    · rw [decide_eq_false_iff_not] at he
      rw [if_neg he] at h
      exact s_insFixFinish L d hrot hs (by rfl) (by rfl) h
        fun m' H'' e hs' => by subst e; exact ⟨_, rfl, rfl, hs'⟩

/-- **`ins_fix`.** -/
theorem insFix_sim (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    (hlk : lookupFun prog (t.f "ins_fix") = .ok t.insFixFn) {z : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Tree.insFixF H z = some H') (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (t.f "ins_fix") [encPtr (some rh0.db), encPtr z] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  refine callAt_none (fr := frIns (encPtr (some rh0.db)) (encPtr z) .null .null .null .null .null (.bool false) (.u32 0)
    (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Tree.insFixF, ← hn] at h
  refine ex_forN_sim Tree.insFixBody (fun s => some s.1) (insRel L rh0) (insQr L rh0)
    (evalIndex_var (by rfl))
    (fun _ _ w ⟨m', p, gp, u, pk, gl, ured, bd, _, e, hs⟩ =>
      ⟨m', p, gp, u, pk, gl, ured, bd, w, by subst e; rfl, hs⟩) ?_
    ⟨m, .null, .null, .null, .null, .null, .bool false, .u32 n, .u32 0, rfl, hs⟩ h
    (fun σ' v ⟨e1, e2⟩ => ⟨e1 ▸ rfl, e2⟩) ?_
  · rintro ⟨H, z⟩ _ cr ⟨m', p0, gp0, u, pk, gl, ured, bd, i, rfl, hs⟩ hm
    simp only [Tree.insFixBody] at hm
    obtain ⟨p, hp, hm⟩ := bind_some hm
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hp ?_
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
    · subst ha
      simp only [reduceCtorEq, if_false] at hm
      obtain ⟨pr, hpr, hm⟩ := bind_some hm
      refine ex_whenB (ev_lnot (ev_red hs (by rfl) hpr)) (fun hb => ?_) (fun hb => ?_)
      · rw [hb, if_pos rfl] at hm
        simp only [pure, Option.some.injEq] at hm
        subst hm
        exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
      · rw [hb, if_neg (by decide)] at hm
        obtain ⟨gp, hgp, hm⟩ := bind_some hm
        refine s_ld (f := .parent) hs (by rfl) (by rfl) hgp ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
        · subst hn
          simp only [if_true, pure, Option.some.injEq] at hm
          subst hm
          exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
        · subst hb'
          simp only [reduceCtorEq, if_false] at hm
          obtain ⟨gl', hgl, hm⟩ := bind_some hm
          refine s_ld (f := .left) hs (by rfl) (by rfl) hgl ?_
          refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
          · rw [if_pos he] at hm
            exact s_insFixHand L true hrot hs hm
          · rw [if_neg he] at hm
            exact s_insFixHand L false hrot hs hm
  · rintro ⟨H, z⟩ _ hf ⟨m', p, gp, u, pk, gl, ured, bd, i, rfl, hs⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_nil ⟨rfl, hs⟩

end insfix

theorem ev_land {m : Mem} {loc : Env} {a b : Expr} {x y : Bool}
    (ha : evalExpr (m.toStore loc) a = .ok (.bool x)) (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .land a b) = .ok (.bool (x && y)) := by
  cases x
  · exact ev_land_false ha
  · exact ev_land_true ha hb

section delfix
variable {t : Layout} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Nat}

/-- `del_fix`'s frame. -/
def frDF (db x xp w wn wf xl xr wnr wfr bd i : Value) : Env :=
  [(DB, db), ("x", x), ("xp", xp), ("w", w), ("wn", wn), ("wf", wf), ("xl", xl), ("xr", xr), ("wnr", wnr),
   ("wfr", wfr), ("bound", bd), ("i", i)]

/-- `del_fix`'s loop state in C. -/
def dfRel (rh0 : Base) (s : Heap Nat × Ptr × Ptr) (σ : CSubset.Store) : Prop :=
  ∃ m' w wn wf xl xr wnr wfr bd i,
    σ = m'.toStore (frDF (encPtr (some rh0.db)) (encPtr s.2.1) (encPtr s.2.2) w wn wf xl xr wnr wfr bd i) ∧ L.St rh0 m' s.1

/-- `del_fix` returns the node to paint black. -/
def dfQr (rh0 : Base) (r : Heap Nat × Ptr) (σ : CSubset.Store) (v : Option Value) : Prop :=
  v = some (encPtr r.2) ∧ L.St rh0 σ.toMem r.1

variable (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))

include hrot in
/-- The common end of `del_fix`'s second case (`delFixEnd`). -/
theorem s_delFixEnd (d : Bool) {dd : Nat} {loc : Env} {xp w wf : Ptr}
    {cr : Ctl (Heap Nat × Ptr × Ptr) (Heap Nat × Ptr)}
    (hs : L.St rh0 m H) (hxp : loc.get? "xp" = some (encPtr xp)) (hw : loc.get? "w" = some (encPtr w))
    (hwf : loc.get? "wf" = some (encPtr wf)) (h : Tree.delFixEnd d H xp w wf = some cr)
    (hdb : loc.get? DB = some (encPtr (some rh0.db)) := by db_rfl) :
    Ex prog (cl prog (dd + 1))
      [.assign (.fld (.deref "w") t.red) (.rd (.fld (.deref "xp") t.red)),
       .assign (.fld (.deref "xp") t.red) (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
         (Stmt.block [.assign (.fld (.deref "wf") t.red) (.lit (.bool false))]),
       .call none (t.rot d) [.rd (.var DB), .rd (.var "xp")],
       .ret (some (.rd t.tRoot))] (m.toStore loc) (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  rw [Tree.delFixEnd] at h
  obtain ⟨xpr, hxpr, h⟩ := bind_some h
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wrRed hs hw (ev_red hs hxp hxpr) h1 fun m1 hs1 => ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wrRed hs1 hxp (ev_lit_bool _) h2 fun m2 hs2 => ?_
  simp only at h
  obtain ⟨H3, h3, h⟩ := ite_bind_some h
  refine ex_joinSt (L := L) (rh0 := rh0) (Hj := H3) ?_ (fun m3 hs3 => ?_)
  · refine ex_whenSome hwf (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h3
      exact s_wrRed hs2 hwf (ev_lit_bool _) h3 fun m' hs' => ex_nil ⟨rfl, rfl, hs'⟩
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h3
      subst h3
      exact ex_nil ⟨rfl, rfl, hs2⟩
  obtain ⟨H4, h4, h⟩ := bind_some h
  simp only [pure, Option.some.injEq] at h
  subst h
  obtain ⟨m4, hc4, hs4⟩ := rot_sim L d (hrot _) hs3 h4 dd
  refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var hxp)) hc4 ?_
  exact ex_ret (x_ret_some (ev_root hs4 hdb)) ⟨_, rfl, rfl, hs4⟩

include hrot in
/-- `del_fix`'s hand once the sibling is known non-null (`delFixRest`). -/
theorem s_delFixRest (d : Bool) {dd : Nat} {x xp w : Ptr} {wn wf xl xr wnr wfr bd i : Value}
    {cr : Ctl (Heap Nat × Ptr × Ptr) (Heap Nat × Ptr)}
    (hs : L.St rh0 m H) (h : Tree.delFixRest d H xp w = some cr) :
    Ex prog (cl prog (dd + 1))
      [.assign (.var "wn") (.rd (.fld (.deref "w") (fname t (kid d)))),
       .assign (.var "wf") (.rd (.fld (.deref "w") (fname t (kid !d)))),
       .assign (.var "wnr") (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wn")) (.null (.strct t.st)))
         (Stmt.block [.assign (.var "wnr") (.rd (.fld (.deref "wn") t.red))]),
       .assign (.var "wfr") (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
         (Stmt.block [.assign (.var "wfr") (.rd (.fld (.deref "wf") t.red))]),
       .cond (.bin .land (.un .lnot (.rd (.var "wnr"))) (.un .lnot (.rd (.var "wfr"))))
         (Stmt.block [.assign (.fld (.deref "w") t.red) (.lit (.bool true)),
           .assign (.var "x") (.rd (.var "xp")),
           .assign (.var "xp") (.rd (.fld (.deref "x") t.parent))])
         (Stmt.block [
           Stmt.when (.un .lnot (.rd (.var "wfr")))
             (Stmt.block [.assign (.fld (.deref "wn") t.red) (.lit (.bool false)),
               .assign (.fld (.deref "w") t.red) (.lit (.bool true)),
               .call none (t.rot !d) [.rd (.var DB), .rd (.var "w")],
               .assign (.var "w") (.rd (.fld (.deref "xp") (fname t (kid !d)))),
               .assign (.var "wf") (.rd (.fld (.deref "w") (fname t (kid !d))))]),
           .assign (.fld (.deref "w") t.red) (.rd (.fld (.deref "xp") t.red)),
           .assign (.fld (.deref "xp") t.red) (.lit (.bool false)),
           Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
             (Stmt.block [.assign (.fld (.deref "wf") t.red) (.lit (.bool false))]),
           .call none (t.rot d) [.rd (.var DB), .rd (.var "xp")],
           .ret (some (.rd t.tRoot))])]
      (m.toStore (frDF (encPtr (some rh0.db)) (encPtr x) (encPtr xp) (encPtr w) wn wf xl xr wnr wfr bd i))
      (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  rw [Tree.delFixRest] at h
  obtain ⟨wn', hwn, h⟩ := bind_some h
  refine s_ld (kid d) hs (by rfl) (by rfl) hwn ?_
  obtain ⟨wf', hwf, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hwf ?_
  obtain ⟨bn, hbn, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hbn ?_
  obtain ⟨bf, hbf, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hbf ?_
  refine ex_ifB (ev_land (ev_lnot (ev_var (by rfl))) (ev_lnot (ev_var (by rfl)))) (fun hb => ?_)
    (fun hb => ?_)
  · rw [if_pos hb] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨xp', hxp', h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at h
    subst h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs1 (by rfl) (by rfl) hxp' ?_
    exact ex_nil ⟨rfl, m1, _, _, _, _, _, _, _, _, _, rfl, hs1⟩
  · rw [if_neg (by rw [hb]; decide)] at h
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun hf => ?_) (fun hf => ?_)
    · rw [if_pos hf] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      obtain ⟨H2, h2, h⟩ := bind_some h
      obtain ⟨H3, h3, h⟩ := bind_some h
      obtain ⟨w2, hw2, h⟩ := bind_some h
      obtain ⟨wf2, hwf2, h⟩ := bind_some h
      refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
      refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
      obtain ⟨m3, hc3, hs3⟩ := rot_sim L (!d) (hrot _) hs2 h3 dd
      refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc3 ?_
      refine s_ld (kid !d) hs3 (by rfl) (by rfl) hw2 ?_
      refine s_ld (kid !d) hs3 (by rfl) (by rfl) hwf2 ?_
      exact s_delFixEnd L hrot d hs3 (by rfl) (by rfl) (by rfl) h
    · rw [if_neg (by rw [hf]; decide)] at h
      exact s_delFixEnd L hrot d hs (by rfl) (by rfl) (by rfl) h

include hrot in
/-- One hand of `del_fix`, `x` the `d`-hand child of `xp`, with the two
guards on the sibling. -/
theorem s_delFixHand (d : Bool) {dd : Nat} {x xp : Ptr} {w wn wf xl xr wnr wfr bd i : Value}
    {cr : Ctl (Heap Nat × Ptr × Ptr) (Heap Nat × Ptr)}
    (hs : L.St rh0 m H) (h : Tree.delFixHand d H x xp = some cr) :
    Ex prog (cl prog (dd + 1)) (Layout.delFixHand t d ++ [])
      (m.toStore (frDF (encPtr (some rh0.db)) (encPtr x) (encPtr xp) w wn wf xl xr wnr wfr bd i))
      (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  simp only [Layout.delFixHand, List.append_nil]
  unfold_body
  rw [Tree.delFixHand] at h
  obtain ⟨w', hw, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hw ?_
  refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · subst hn
    simp only [if_true, pure, Option.some.injEq] at h
    subst h
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
  subst ha
  simp only [reduceCtorEq, if_false] at h
  obtain ⟨wr, hwr, h⟩ := bind_some h
  refine ex_whenB (ev_red hs (by rfl) hwr) (fun hb => ?_) (fun hb => ?_)
  · rw [hb, if_pos rfl] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨H2, h2, h⟩ := bind_some h
    obtain ⟨H3, h3, h⟩ := bind_some h
    obtain ⟨w2, hw2, h⟩ := bind_some h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
    obtain ⟨m3, hc3, hs3⟩ := rot_sim L d (hrot _) hs2 h3 dd
    refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc3 ?_
    refine s_ld (kid !d) hs3 (by rfl) (by rfl) hw2 ?_
    rw [Tree.delFixGuard] at h
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at h
      subst h
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs3⟩
    · subst hb'
      simp only [reduceCtorEq, if_false] at h
      exact s_delFixRest L hrot d hs3 h
  · rw [hb, if_neg (by decide)] at h
    rw [Tree.delFixGuard] at h
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
    · cases hn
    · cases hb'
      simp only [reduceCtorEq, if_false] at h
      exact s_delFixRest L hrot d hs h

include hrot in
/-- **`del_fix`.** -/
theorem delFix_sim (hlk : lookupFun prog (t.f "del_fix") = .ok t.delFixFn) {x xp r : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Tree.delFixF H x xp = some (H', r))
    (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (t.f "del_fix") [encPtr (some rh0.db), encPtr x, encPtr xp] =
      .ok (m', some (encPtr r)) ∧ L.St rh0 m' H' := by
  refine callAt_some (P := fun m' v => v = encPtr r ∧ L.St rh0 m' H') (args := [encPtr (some rh0.db), encPtr x, encPtr xp])
    (fr := frDF (encPtr (some rh0.db)) (encPtr x) (encPtr xp) .null .null .null .null (.bool false) (.bool false)
      (.bool false) (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
    |> fun ⟨m', v, hcall, e, hs'⟩ => ⟨m', e ▸ hcall, hs'⟩
  unfold_body
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Tree.delFixF, ← hn] at h
  refine ex_forN_sim Tree.delFixBody (fun s => some (s.1, s.2.1)) (dfRel L rh0) (dfQr L rh0)
    (evalIndex_var (by rfl))
    (fun _ _ v ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, _, e, hs⟩ =>
      ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, v, by subst e; rfl, hs⟩) ?_
    ⟨m, .null, .null, .null, .null, .bool false, .bool false, .bool false, .u32 n, .u32 0, rfl, hs⟩ h
    (fun σ' v ⟨e1, e2⟩ => ⟨_, e1, rfl, e2⟩) ?_
  · rintro ⟨H, x, xp⟩ _ cr ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, i, rfl, hs⟩ hm
    simp only [Tree.delFixBody] at hm
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
    subst ha
    simp only [reduceCtorEq, if_false] at hm
    obtain ⟨xr', hxr, hm⟩ := bind_some hm
    refine s_redOf hs (by decide) (by rfl) (by rfl) hxr ?_
    refine ex_whenB (ev_var (by rfl)) (fun hb => ?_) (fun hb => ?_)
    · rw [hb, if_pos rfl] at hm
      simp only [pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
    · rw [hb, if_neg (by decide)] at hm
      obtain ⟨xl', hxl, hm⟩ := bind_some hm
      refine s_ld (f := .left) hs (by rfl) (by rfl) hxl ?_
      refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
      · rw [if_pos he] at hm
        exact s_delFixHand L hrot true hs hm
      · rw [if_neg he] at hm
        exact s_delFixHand L hrot false hs hm
  · rintro ⟨H, x, xp⟩ _ hf ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, i, rfl, hs⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩

end delfix

section remove
variable {t : Layout} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Nat}

/-- `tree_remove`'s frame. -/
def frRem (db z y x xp zl zr yp yred : Value) : Env :=
  [(DB, db), ("z", z), ("y", y), ("x", x), ("xp", xp), ("zl", zl), ("zr", zr), ("yp", yp), ("yred", yred)]

/-- The end of `tree_remove` (`removeTail`): the fix-up when a black node
left, then `z`'s links cleared. -/
def remTail (t : Layout) : List Stmt :=
  [Stmt.when (.un .lnot (.rd (.var "yred"))) (Stmt.block [
     .call (some "x") (t.f "del_fix") [.rd (.var DB), .rd (.var "x"), .rd (.var "xp")],
     Stmt.when (.bin .ne (.rd (.var "x")) (.null (.strct t.st)))
       (Stmt.block [.assign (.fld (.deref "x") t.red) (.lit (.bool false))])]),
   .assign (.fld (.deref "z") t.left) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.right) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.parent) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.red) (.lit (.bool false))]

/-- What `tree_remove` establishes. -/
def RemPost (rh0 : Base) (H' : Heap Nat) (σ : CSubset.Store) (o : Outcome) : Prop :=
  outV o = none ∧ L.St rh0 σ.toMem H'

variable (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
  (hdf : lookupFun prog (t.f "del_fix") = .ok t.delFixFn)
  (htr : lookupFun prog (t.f "transplant") = .ok t.transplantFn)
  (hmin : lookupFun prog (t.f "min") = .ok t.minFn)

/-- `z`'s links cleared, at the end of `tree_remove`. -/
theorem s_clearZ {c : Cl} {loc : Env} {z : Ptr} (hs : L.St rh0 m H)
    (hz : loc.get? "z" = some (encPtr z))
    (h : (do
      let H ← H.wr z .left none
      let H ← H.wr z .right none
      let H ← H.wr z .parent none
      H.wrRed z false) = some H') :
    Ex prog c [.assign (.fld (.deref "z") t.left) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.right) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.parent) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.red) (.lit (.bool false))] (m.toStore loc) (RemPost L rh0 H') := by
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .left) hs hz (ev_null _) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .right) hs2 hz (ev_null _) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wr (f := .parent) hs3 hz (ev_null _) h4 fun m4 hs4 => ?_
  exact s_wrRed hs4 hz (ev_lit_bool _) h fun m5 hs5 => ex_nil ⟨rfl, hs5⟩

include hrot hdf in
theorem s_removeTail {dd : Nat} {z x xp : Ptr} {y zl zr yp : Value} {yred : Bool}
    (hs : L.St rh0 m H) (hc : L.cnt0 rh0 + 1 < 2 ^ 32)
    (h : Tree.removeTail H z x xp yred = some H') :
    Ex prog (cl prog (dd + 2)) (remTail t)
      (m.toStore (frRem (encPtr (some rh0.db)) (encPtr z) y (encPtr x) (encPtr xp) zl zr yp (.bool yred))) (RemPost L rh0 H') := by
  unfold remTail
  rw [Tree.removeTail] at h
  simp only at h
  cases yred
  · rw [if_pos (show (!false) = true from rfl)] at h
    obtain ⟨⟨Hd, r⟩, hd, h⟩ := bind_some h
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun _ => ?_) (fun hb => absurd hb (by decide))
    obtain ⟨m2, hc2, hs2⟩ := delFix_sim L hrot hdf hs (by rw [hs.cnt]; exact hc) hd dd
    refine ex_call_to (by rfl) (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc2 ?_
    refine ex_whenSome (by rfl) (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      exact s_wrRed hs2 (by rfl) (ev_lit_bool _) h1 fun m3 hs3 => s_clearZ L hs3 (by rfl) h
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false] at h
      obtain ⟨a, ha, h⟩ := bind_some h
      simp only [pure, Option.some.injEq] at ha
      subst ha
      exact s_clearZ L hs2 (by rfl) h
  · rw [if_neg (by decide)] at h
    obtain ⟨a, ha, h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at ha
    subst ha
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun hb => absurd hb (by decide)) (fun _ => ?_)
    exact s_clearZ L hs (by rfl) h

include hrot hdf htr in
/-- `y` takes `z`'s place (`removeTwo`), then the end. -/
theorem s_removeTwo {dd : Nat} {z zl y x xp : Ptr} {zr yp : Value} {yred : Bool}
    (hs : L.St rh0 m H) (hc : L.cnt0 rh0 + 1 < 2 ^ 32)
    (h : Tree.removeTwo H z zl y x xp yred = some H') :
    Ex prog (cl prog (dd + 2))
      ([.call none (t.f "transplant") [.rd (.var DB), .rd (.var "z"), .rd (.var "y")],
        .assign (.fld (.deref "y") t.left) (.rd (.var "zl")),
        .assign (.fld (.deref "zl") t.parent) (.rd (.var "y")),
        .assign (.fld (.deref "y") t.red) (.rd (.fld (.deref "z") t.red))] ++ remTail t)
      (m.toStore (frRem (encPtr (some rh0.db)) (encPtr z) (encPtr y) (encPtr x) (encPtr xp) (encPtr zl) zr yp (.bool yred)))
      (RemPost L rh0 H') := by
  rw [Tree.removeTwo] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
  refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .left) hs1 (by rfl) (ev_var (by rfl)) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
  obtain ⟨zred, hzr, h⟩ := bind_some h
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wrRed hs3 (by rfl) (ev_red hs3 (by rfl) hzr) h4 fun m4 hs4 => ?_
  exact s_removeTail L hrot hdf hs4 hc h

include hrot hdf htr hmin in
/-- **`tree_remove`.** -/
theorem remove_sim (hlk : lookupFun prog (t.f "tree_remove") = .ok t.removeFn) {z : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Tree.treeRemoveF H z = some H') (dd : Nat) :
    ∃ m', callAt prog (dd + 2) m (t.f "tree_remove") [encPtr (some rh0.db), encPtr z] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  have hc' : L.cnt0 rh0 + 1 < 2 ^ 32 := by rw [← hs.cnt]; exact hc
  refine callAt_none (fr := frRem (encPtr (some rh0.db)) (encPtr z) .null .null .null .null .null .null (.bool false))
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Tree.treeRemoveF] at h
  dsimp only at h
  refine s_var (by rfl) (ev_var (by rfl)) ?_
  obtain ⟨yred, hyr, h⟩ := bind_some h
  refine s_ldRed hs (by rfl) (by rfl) hyr ?_
  obtain ⟨zl, hzl, h⟩ := bind_some h
  refine s_ld (f := .left) hs (by rfl) (by rfl) hzl ?_
  obtain ⟨zr, hzr, h⟩ := bind_some h
  refine s_ld (f := .right) hs (by rfl) (by rfl) hzr ?_
  refine ex_ifNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · rw [if_pos hn] at h
    obtain ⟨xp, hxp, h⟩ := bind_some h
    obtain ⟨H1, h1, h⟩ := bind_some h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hxp ?_
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    exact s_removeTail L hrot hdf hs1 hc' h
  rw [if_neg (by rw [ha]; exact Option.some_ne_none a)] at h
  refine ex_ifNull (by rfl) (fun hn => ?_) (fun b hb => ?_)
  · rw [if_pos hn] at h
    obtain ⟨xp, hxp, h⟩ := bind_some h
    obtain ⟨H1, h1, h⟩ := bind_some h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hxp ?_
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    exact s_removeTail L hrot hdf hs1 hc' h
  rw [if_neg (by rw [hb]; exact Option.some_ne_none b)] at h
  obtain ⟨y, hy, h⟩ := bind_some h
  have hm := min_sim L hmin hs hc hy (dd + 1)
  refine ex_call_to (by rfl) (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hm ?_
  obtain ⟨yred', hyr', h⟩ := bind_some h
  refine s_ldRed hs (by rfl) (by rfl) hyr' ?_
  obtain ⟨x, hx, h⟩ := bind_some h
  refine s_ld (f := .right) hs (by rfl) (by rfl) hx ?_
  obtain ⟨yp, hyp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs (by rfl) (by rfl) hyp ?_
  refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
  · rw [if_pos he] at h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    exact s_removeTwo L hrot hdf htr hs hc' h
  · rw [if_neg he] at h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    obtain ⟨H2, h2, h⟩ := bind_some h
    refine s_wr (f := .right) hs1 (by rfl) (ev_var (by rfl)) h2 fun m2 hs2 => ?_
    obtain ⟨H3, h3, h⟩ := bind_some h
    refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
    exact s_removeTwo L hrot hdf htr hs3 hc' h

end remove


end Amcc.Containers.OrdList.TreeC
