import Amcc.View.Check
import Amcc.Logic.Ex

/-!
# A client's code, on the database

`VEx V c ss s loc Q`: the block `ss`, run with locals `loc` from any memory
that holds the database `s`, ends in a memory holding some `s'` with
`Q s' loc' o`, or stops at a trap (a refused allocation; fail-stop). A
client proves its code with the rules below and never sees memory:

* `vex_nil`: the empty block;
* `vex_insert`, `vex_remove`: a call of an index's generated `Insert` or
  `Remove`: the database with the row added or erased;
* `vex_set`: a write of a value field no index reads;
* `vex_cond`, `vex_skip`, `vex_trap`: control.

Expressions are evaluated on the database (`VEval`): locals, value fields
(`veval_fld`), and operators on them.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP)

variable {p : Program}

/-- **A block, on the database.** -/
def VSch.VEx (V : VSch p) (c : Cl) (ss : List Stmt) (s : State V.np V.ni) (loc : Env)
    (Q : State V.np V.ni → Env → Outcome → Prop) : Prop :=
  ∀ m, V.Abs m s → ExT p c ss (m.toStore loc) (fun σ o => ∃ s', V.Abs σ.toMem s' ∧ Q s' σ.loc o)

/-- **An expression, on the database**: it evaluates to `v` in every memory holding `s`. -/
def VSch.VEval (V : VSch p) (s : State V.np V.ni) (loc : Env) (e : Expr) (v : Value) : Prop :=
  ∀ m, V.Abs m s → evalExpr (m.toStore loc) e = .ok v

/-- Argument lists, on the database. -/
def VSch.VArgs (V : VSch p) (s : State V.np V.ni) (loc : Env) (es : List Expr) (vs : List Value) : Prop :=
  ∀ m, V.Abs m s → es.mapM (evalExpr (m.toStore loc)) = .ok vs

variable {V : VSch p} {c : Cl} {s : State V.np V.ni} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop}
  {as : List Stmt}

section eval

theorem veval_of {e : Expr} {v : Value} (h : ∀ m : Mem, evalExpr (m.toStore loc) e = .ok v) : V.VEval s loc e v :=
  fun m _ => h m

theorem veval_var {x : Ident} {v : Value} (h : loc.get? x = some v) : V.VEval s loc (.rd (.var x)) v :=
  fun _ _ => ev_var h

/-- **Reading a value field.** -/
theorem veval_fld {x f : Ident} {y : Obj} (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y f) :
    V.VEval s loc (.rd (.fld (.deref x) f)) (s.val y f) :=
  fun _ ⟨_, hA⟩ => ev_pq hx (field_read hA hy)

theorem veval_bin {o : BinOp} (h1 : o ≠ .land) (h2 : o ≠ .lor) {a b : Expr} {va vb w : Value}
    (ha : V.VEval s loc a va) (hb : V.VEval s loc b vb) (hw : evalBin o va vb = .ok w) :
    V.VEval s loc (.bin o a b) w :=
  fun m hA => ev_bin_ok h1 h2 (ha m hA) (hb m hA) hw

theorem veval_un {o : UnOp} {a : Expr} {va w : Value} (ha : V.VEval s loc a va) (hw : evalUn o va = .ok w) :
    V.VEval s loc (.un o a) w :=
  fun m hA => by rw [ev_un (ha m hA), hw]

theorem vargs_nil : V.VArgs s loc [] [] := fun _ _ => rfl

theorem vargs_cons {e : Expr} {es : List Expr} {v : Value} {vs : List Value} (h : V.VEval s loc e v)
    (hs : V.VArgs s loc es vs) : V.VArgs s loc (e :: es) (v :: vs) :=
  fun m hA => mapM_evalExpr_cons (h m hA) (hs m hA)

end eval

theorem vex_nil (h : Q s loc .normal) : V.VEx c [] s loc Q :=
  fun m hA => Or.inl (ex_nil ⟨s, by rwa [Mem.toStore_toMem], h⟩)

/-- **Calling an index's insert.** -/
theorem vex_insert (hN : V.NamesOk) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : ∀ m, V.Abs m s → (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o ∨ ∃ c, (V.ix k).roomC = some c ∧ (s.ix k o).length + 1 ≤ c)
    {f : Ident} (hf : f = (V.ixc k).fn (V.spec s k).insOp)
    {args : List Expr} (hargs : V.VArgs s loc args (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx (cl p (d + (V.ix k).kIns + 1)) as (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) loc Q) :
    V.VEx (cl p (d + (V.ix k).kIns + 1)) (.call none f args :: as) s loc Q := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_insert hN hA ho hb hout (hfit m ⟨F, hA⟩) hlen hroom d
  exact ext_cons (x_call_none (hargs m ⟨F, hA⟩) hc) (hk m' ⟨F, hA'⟩)

/-- **Calling an index's remove.** -/
theorem vex_remove (hN : V.NamesOk) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.ix k o) {f : Ident} (hf : f = (V.ixc k).fn "Remove")
    {args : List Expr} (hargs : V.VArgs s loc args (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx (cl p (d + (V.ix k).kRem + 1)) as (s.setIx k o ((s.ix k o).erase b)) loc Q) :
    V.VEx (cl p (d + (V.ix k).kRem + 1)) (.call none f args :: as) s loc Q := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_remove hN hA ho hb d
  exact ext_cons (x_call_none (hargs m ⟨F, hA⟩) hc) (hk m' ⟨F, hA'⟩)

/-- **Writing a value field no index reads.** -/
theorem vex_set (hN : V.NamesOk) {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hg : V.FieldFree g)
    (he : V.VEval s loc e v) (hk : V.VEx c as (s.setVal y g v) loc Q) :
    V.VEx c (.assign (.fld (.deref x) g) e :: as) s loc Q := by
  intro m ⟨F, hA⟩
  exact ext_cons (x_set_pq hx (field_read hA hy) (he m ⟨F, hA⟩)) (hk _ ⟨F, field_write hN hA hy hg v⟩)

/-- **Writing a value field under `WriteOk`** (a key of indexes the row is not in). -/
theorem vex_setW (hN : V.NamesOk) {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hg : V.WriteOk s y g v)
    (he : V.VEval s loc e v) (hk : V.VEx c as (s.setVal y g v) loc Q) :
    V.VEx c (.assign (.fld (.deref x) g) e :: as) s loc Q := by
  intro m ⟨F, hA⟩
  exact ext_cons (x_set_pq hx (field_read hA hy) (he m ⟨F, hA⟩)) (hk _ ⟨F, field_writeW hN hA hy hg⟩)

theorem vex_cond {e : Expr} {a b : Stmt} {β : Bool} (he : V.VEval s loc e (.bool β))
    (hk : V.VEx c ((if β then a else b) :: as) s loc Q) : V.VEx c (.cond e a b :: as) s loc Q := by
  intro m hA
  rcases hk m hA with h | h
  · exact Or.inl (ex_cond (he m hA) h)
  · exact Or.inr (tp_cond (he m hA) h)

theorem vex_skip (hk : V.VEx c as s loc Q) : V.VEx c (.skip :: as) s loc Q :=
  fun m hA => ext_cons rfl (hk m hA)

theorem vex_trap (k : Nat) : V.VEx c (.trap k :: as) s loc Q :=
  fun _ _ => Or.inr (tp_head (execAt_trap' k _))

end Amcc.View
