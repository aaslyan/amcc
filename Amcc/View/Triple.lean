import Amcc.View.Check
import Amcc.Logic.Ex
import Amcc.Logic.ProgExt

/-!
# A client's code, on the database

`VEx V q c ss s loc Q T`: the block `ss`, run in program `q` (the client's,
holding the generated functions: `ExtOf p q`) with locals `loc` from any
memory that holds the database `s`, ends in a memory holding some `s'` with
`Q s' loc' o`, the trace and the host as they were, or stops at a trap whose
code `T` allows (`T := fun _ => False`: no trap). A client proves its code
with the rules below and never sees memory:

* `vex_nil`, `vex_ret`: the end of the block, a return;
* `vex_insert`, `vex_remove`: a call of an index's generated `Insert` or
  `Remove`: the database with the row added or erased;
* `vex_set`: a write of a value field no index reads;
* `vex_svar`: a write of a local;
* `vex_cond`, `vex_skip`, `vex_trap`: control.

`vcall` runs a client function proved this way.

Expressions are evaluated on the database (`VEval`): locals, value fields
(`veval_fld`), and operators on them.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP)

variable {p : Program}

/-- What a block ends in, from memory `m`: the trace and the host kept, and a
memory holding a database that `Q` accepts. -/
def VSch.Post (V : VSch p) (m : Mem) (Q : State V.np V.ni → Env → Outcome → Prop) :
    CSubset.Store → Outcome → Prop :=
  fun σ o => σ.tr = m.tr ∧ σ.host = m.host ∧ ∃ s', V.Abs σ.toMem s' ∧ Q s' σ.loc o

/-- **A block, on the database.** -/
def VSch.VEx (V : VSch p) (q : Program) (c : Cl) (ss : List Stmt) (s : State V.np V.ni) (loc : Env)
    (Q : State V.np V.ni → Env → Outcome → Prop) (T : Nat → Prop := fun _ => True) : Prop :=
  ∀ m, V.Abs m s → ExK q c ss (m.toStore loc) (V.Post m Q) T

/-- **An expression, on the database**: it evaluates to `v` in every memory holding `s`. -/
def VSch.VEval (V : VSch p) (s : State V.np V.ni) (loc : Env) (e : Expr) (v : Value) : Prop :=
  ∀ m, V.Abs m s → evalExpr (m.toStore loc) e = .ok v

/-- Argument lists, on the database. -/
def VSch.VArgs (V : VSch p) (s : State V.np V.ni) (loc : Env) (es : List Expr) (vs : List Value) : Prop :=
  ∀ m, V.Abs m s → es.mapM (evalExpr (m.toStore loc)) = .ok vs

variable {V : VSch p} {q : Program} {c : Cl} {s : State V.np V.ni} {loc : Env}
  {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop} {as : List Stmt}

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

/-- `(t) e`. -/
theorem veval_cast {t : ScalarTy} {e : Expr} {v w : Value} (he : V.VEval s loc e v) (hw : evalCast t v = .ok w) :
    V.VEval s loc (.cast t e) w :=
  fun m hA => by simp only [evalExpr, he m hA, bind, Except.bind, hw]

/-- `c ? a : b`. -/
theorem veval_cond {c a b : Expr} {y : Bool} {va vb : Value} (hc : V.VEval s loc c (.bool y))
    (ha : V.VEval s loc a va) (hb : V.VEval s loc b vb) : V.VEval s loc (.cond c a b) (if y then va else vb) :=
  fun m hA => by
    simp only [evalExpr, hc m hA, ha m hA, hb m hA, bind, Except.bind]
    cases y <;> rfl

theorem vargs_nil : V.VArgs s loc [] [] := fun _ _ => rfl

theorem vargs_cons {e : Expr} {es : List Expr} {v : Value} {vs : List Value} (h : V.VEval s loc e v)
    (hs : V.VArgs s loc es vs) : V.VArgs s loc (e :: es) (v :: vs) :=
  fun m hA => mapM_evalExpr_cons (h m hA) (hs m hA)

end eval

theorem post_mono {m m' : Mem} (h : m'.tr = m.tr ∧ m'.host = m.host) {σ : CSubset.Store} {o : Outcome}
    (hp : V.Post m' Q σ o) : V.Post m Q σ o :=
  ⟨hp.1.trans h.1, hp.2.1.trans h.2, hp.2.2⟩

/-- A statement that returns normally into a memory holding `s'`. -/
theorem vex_step {m m' : Mem} {loc' : Env} {s' : State V.np V.ni} {a : Stmt}
    (hx : execAt q c a (m.toStore loc) = .ok (m'.toStore loc', .normal)) (hio : m'.tr = m.tr ∧ m'.host = m.host)
    (hA : V.Abs m' s') (hk : V.VEx q c as s' loc' Q T) : ExK q c (a :: as) (m.toStore loc) (V.Post m Q) T :=
  exk_cons hx (exk_mono (hk m' hA) (fun _ _ h => post_mono hio h))

/-- A field write keeps the trace and the host. -/
theorem wrP_io (m : Mem) (r : Path) (f : Ident) (w : Value) : (wrP m r f w).tr = m.tr ∧ (wrP m r f w).host = m.host := by
  unfold wrP
  split
  · next σ h => have := writePath_io h; exact ⟨this.2, this.1⟩
  · exact ⟨rfl, rfl⟩

theorem vex_nil (h : Q s loc .normal) : V.VEx q c [] s loc Q T :=
  fun m hA => Or.inl (ex_nil ⟨rfl, rfl, s, by rwa [Mem.toStore_toMem], h⟩)

/-- **Returning a value.** -/
theorem vex_ret {e : Expr} {v : Value} (he : V.VEval s loc e v) (h : Q s loc (.ret (some v))) :
    V.VEx q c (.ret (some e) :: as) s loc Q T :=
  fun m hA => exk_ret (by simp only [execAt, he m hA, bind, Except.bind]; rfl)
    ⟨rfl, rfl, s, by rwa [Mem.toStore_toMem], h⟩

/-- **Writing a local.** -/
theorem vex_svar {x : Ident} {e : Expr} {v : Value} (hx : (loc.get? x).isSome) (he : V.VEval s loc e v)
    (hk : V.VEx q c as s (loc.set x v) Q T) : V.VEx q c (.assign (.var x) e :: as) s loc Q T := by
  intro m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_set_var hv0 (he m hA)) ⟨rfl, rfl⟩ hA hk

/-- **Calling an index's insert.** -/
theorem vex_insert (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : ∀ m, V.Abs m s → (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o ∨ ∃ c, (V.ix k).roomC = some c ∧ (s.ix k o).length + 1 ≤ c)
    {f : Ident} (hf : f = (V.ixc k).fn (V.spec s k).insOp)
    {args : List Expr} (hargs : V.VArgs s loc args (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx q (cl q (d + (V.ix k).kIns + 1)) as (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) loc Q T) :
    V.VEx q (cl q (d + (V.ix k).kIns + 1)) (.call none f args :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_insert hN hA ho hb hout (hfit m ⟨F, hA⟩) hlen hroom d
  exact vex_step (x_call_none (hargs m ⟨F, hA⟩) (callAt_extOf hE hc)) (callAt_io V.hf hc) ⟨F, hA'⟩ hk

/-- **Calling an index's remove.** -/
theorem vex_remove (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.ix k o) {f : Ident} (hf : f = (V.ixc k).fn "Remove")
    {args : List Expr} (hargs : V.VArgs s loc args (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx q (cl q (d + (V.ix k).kRem + 1)) as (s.setIx k o ((s.ix k o).erase b)) loc Q T) :
    V.VEx q (cl q (d + (V.ix k).kRem + 1)) (.call none f args :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_remove hN hA ho hb d
  exact vex_step (x_call_none (hargs m ⟨F, hA⟩) (callAt_extOf hE hc)) (callAt_io V.hf hc) ⟨F, hA'⟩ hk

/-- **Writing a value field no index reads.** -/
theorem vex_set (hN : V.NamesOk) {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hg : V.FieldFree g)
    (he : V.VEval s loc e v) (hk : V.VEx q c as (s.setVal y g v) loc Q T) :
    V.VEx q c (.assign (.fld (.deref x) g) e :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  exact vex_step (x_set_pq hx (field_read hA hy) (he m ⟨F, hA⟩)) (wrP_io _ _ _ _)
    ⟨F, field_write hN hA hy hg v⟩ hk

/-- **Writing a value field under `WriteOk`** (a key of indexes the row is not in). -/
theorem vex_setW (hN : V.NamesOk) {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hg : V.WriteOk s y g v)
    (he : V.VEval s loc e v) (hk : V.VEx q c as (s.setVal y g v) loc Q T) :
    V.VEx q c (.assign (.fld (.deref x) g) e :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  exact vex_step (x_set_pq hx (field_read hA hy) (he m ⟨F, hA⟩)) (wrP_io _ _ _ _)
    ⟨F, field_writeW hN hA hy hg⟩ hk

theorem vex_cond {e : Expr} {a b : Stmt} {β : Bool} (he : V.VEval s loc e (.bool β))
    (hk : V.VEx q c ((if β then a else b) :: as) s loc Q T) : V.VEx q c (.cond e a b :: as) s loc Q T :=
  fun m hA => exk_cond (he m hA) (hk m hA)

theorem vex_blk {ss : List Stmt} (hk : V.VEx q c (ss ++ as) s loc Q T) : V.VEx q c (Stmt.block ss :: as) s loc Q T :=
  fun m hA => exk_blk (hk m hA)

theorem vex_skip (hk : V.VEx q c as s loc Q T) : V.VEx q c (.skip :: as) s loc Q T :=
  fun m hA => exk_cons rfl (hk m hA)

theorem vex_trap {k : Nat} (hT : T k) : V.VEx q c (.trap k :: as) s loc Q T :=
  fun _ _ => exk_head hT (execAt_trap' k _)

/-- **Calling an index's insert that returns a value** (the hashes' `InsertMaybe`):
the local `x` holds what it returns. -/
theorem vex_insertR (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : ∀ m, V.Abs m s → (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o ∨ ∃ c, (V.ix k).roomC = some c ∧ (s.ix k o).length + 1 ≤ c)
    {x : Ident} (hx : (loc.get? x).isSome) {w : Value} (hret : (V.spec s k).insRet = some w)
    {f : Ident} (hf : f = (V.ixc k).fn (V.spec s k).insOp)
    {args : List Expr} (hargs : V.VArgs s loc args (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]))
    (hk : V.VEx q (cl q (d + (V.ix k).kIns + 1)) as (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b))
      (loc.set x w) Q T) :
    V.VEx q (cl q (d + (V.ix k).kIns + 1)) (.call (some x) f args :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  subst hf
  obtain ⟨m', hc, hA'⟩ := ix_insert hN hA ho hb hout (hfit m ⟨F, hA⟩) hlen hroom d
  rw [hret] at hc
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_call_some hv0 (hargs m ⟨F, hA⟩) (callAt_extOf hE hc)) (callAt_io V.hf hc) ⟨F, hA'⟩ hk

/-- **A `forN` loop, on the database**, by an invariant on the database and the locals. -/
theorem vex_forN {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat}
    (hb : ∀ m, V.Abs m s → evalIndex (m.toStore loc) bd = .ok n)
    (I : Nat → State V.np V.ni → Env → Prop) (h0 : I 0 s loc)
    (hstep : ∀ i s' loc', i < n → I i s' loc' →
      V.VEx q c ss s' (loc'.set x (.u32 (UInt32.ofNat i))) (fun s'' loc'' o => o = .normal ∧ I (i + 1) s'' loc'') T)
    (hk : ∀ s' loc', I n s' loc' → V.VEx q c as s' (loc'.set x (.u32 (UInt32.ofNat n))) Q T) :
    V.VEx q c (.forN x bd (Stmt.block ss) :: as) s loc Q T := by
  intro m hA
  refine exk_forN_inv (hb m hA)
    (fun i σ => σ.tr = m.tr ∧ σ.host = m.host ∧ ∃ s', V.Abs σ.toMem s' ∧ I i s' σ.loc)
    (fun i σ hi ⟨h1, h2, s', hA', hI⟩ => exk_mono (hstep i s' σ.loc hi hI σ.toMem hA')
      (fun σ₁ o ⟨e1, e2, s'', hA'', ho, hI'⟩ => ⟨ho, e1.trans h1, e2.trans h2, s'', hA'', hI'⟩))
    ⟨rfl, rfl, s, by rwa [Mem.toStore_toMem], h0⟩
    (fun σ' ⟨h1, h2, s', hA', hI⟩ => exk_mono (hk s' σ'.loc hI σ'.toMem hA') (fun _ _ h => post_mono ⟨h1, h2⟩ h))

/-- **A client function, on the database**: from a memory holding `s`, the call
returns into a memory holding some `s'` with `R s' r` (`r` the value it
returns), the trace and the host kept, or stops at a trap `T` allows. -/
theorem vcall {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env} {ss : List Stmt}
    {R : State V.np V.ni → Option Value → Prop}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr) (hb : fd.body = Stmt.block ss)
    (h : V.VEx q (cl q d) ss s fr (fun s' _ o => R s' (outV o)) T) {m : Mem} (hA : V.Abs m s) :
    (∃ m' r, callAt q d m f args = .ok (m', r) ∧ m'.tr = m.tr ∧ m'.host = m.host ∧ ∃ s', V.Abs m' s' ∧ R s' r) ∨
      ∃ k, T k ∧ callAt q d m f args = .error (.trap k) :=
  callAt_exk (R := fun m' r => m'.tr = m.tr ∧ m'.host = m.host ∧ ∃ s', V.Abs m' s' ∧ R s' r) hlk (hfr m) hb
    (exk_mono (h m hA) (fun σ o ⟨h1, h2, s', h3, h4⟩ => ⟨h1, h2, s', h3, h4⟩))

end Amcc.View
