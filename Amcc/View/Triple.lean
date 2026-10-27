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
* `vex_set`: a write of a value field no index reads.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP)

variable {p : Program}

/-- **A block, on the database.** -/
def VSch.VEx (V : VSch p) (c : Cl) (ss : List Stmt) (s : State V.np V.ni) (loc : Env)
    (Q : State V.np V.ni → Env → Outcome → Prop) : Prop :=
  ∀ m, V.Abs m s → ExT p c ss (m.toStore loc) (fun σ o => ∃ s', V.Abs σ.toMem s' ∧ Q s' σ.loc o)

variable {V : VSch p} {c : Cl} {s : State V.np V.ni} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop}
  {as : List Stmt}

theorem vex_nil (h : Q s loc .normal) : V.VEx c [] s loc Q :=
  fun m hA => Or.inl (ex_nil ⟨s, by rwa [Mem.toStore_toMem], h⟩)

/-- **Calling an index's insert.** -/
theorem vex_insert (hN : V.NamesOk) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : ∀ m, V.Abs m s → (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29) {f : Ident} (hf : f = (V.ixc k).fn (V.spec s k).insOp)
    {args : List Expr}
    (hargs : ∀ m : Mem, args.mapM (evalExpr (m.toStore loc)) = .ok (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx (cl p (d + (V.ix k).kIns + 1)) as (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) loc Q) :
    V.VEx (cl p (d + (V.ix k).kIns + 1)) (.call none f args :: as) s loc Q := by
  intro m ⟨F, hA⟩
  subst hf
  rcases ix_insert hN hA ho hb hout (hfit m ⟨F, hA⟩) hlen d with ⟨m', hc, hA'⟩ | ⟨e, hc⟩
  · exact ext_cons (x_call_none (hargs m) hc) (hk m' ⟨F, hA'⟩)
  · exact Or.inr (tp_call (hargs m) hc)

/-- **Calling an index's remove.** -/
theorem vex_remove (hN : V.NamesOk) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.ix k o) {f : Ident} (hf : f = (V.ixc k).fn "Remove")
    {args : List Expr}
    (hargs : ∀ m : Mem, args.mapM (evalExpr (m.toStore loc)) = .ok (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx (cl p (d + (V.ix k).kRem + 1)) as (s.setIx k o ((s.ix k o).erase b)) loc Q) :
    V.VEx (cl p (d + (V.ix k).kRem + 1)) (.call none f args :: as) s loc Q := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_remove hN hA ho hb d
  exact ext_cons (x_call_none (hargs m) hc) (hk m' ⟨F, hA'⟩)

/-- **Writing a value field no index reads.** -/
theorem vex_set (hN : V.NamesOk) {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hg : V.FieldFree g)
    (he : ∀ m : Mem, evalExpr (m.toStore loc) e = .ok v) (hk : V.VEx c as (s.setVal y g v) loc Q) :
    V.VEx c (.assign (.fld (.deref x) g) e :: as) s loc Q := by
  intro m ⟨F, hA⟩
  exact ext_cons (x_set_pq hx (field_read hA hy) (he m)) (hk _ ⟨F, field_write hN hA hy hg v⟩)

end Amcc.View
