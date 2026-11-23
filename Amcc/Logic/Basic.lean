import Amcc.CSubset.Calls
import Amcc.Logic.DbSimp

/-!
# A program logic for the C subset

Symbolic-execution lemmas for AMCC's evaluator (`CSubset.execAt`,
`CSubset.callFun`), for the statement and expression shapes the container
templates use. Moved from the multi-asset exchange's `Store/C/Logic.lean`
(namespace renamed, text otherwise unchanged). The state is always written
`m.toStore loc`: a memory `m` (globals and heap, symbolic) and a frame `loc`
(the callee's locals, a concrete association list once `buildFrame` has run).
A field write produces `wrB m b f w` (heap row `b`) or `wrG m g f w` (field
of global `g`); a local write produces `loc.set x w`. Reads of memory are
`rdB m b f` and `rdG m g f`, and the frame lemmas say a write to one field is
invisible at every other field, *whatever the blocks*, so reading a field the
code has not written since needs no case split on aliasing.

## Shapes covered

| C                                  | statement / expression               | lemma               |
| ---------------------------------- | ------------------------------------ | ------------------- |
| `x = e;` (local)                   | `.assign (.var x) e`                 | `x_set_var`         |
| `p->f = e;`                        | `.assign (.fld (.deref p) f) e`      | `x_set_pf`          |
| `db->f = e;` (the database)        | `.assign (.fld (.deref x) f) e`      | `x_set_g`           |
| `g.f = e;` (a global)              | `.assign (.fld (.glob g) f) e`       | `x_set_glob`        |
| `{ s; ss }`                        | `Stmt.block (s :: ss)`               | `x_block_cons`, `x_block_cons_ret`, `x_block_nil` |
| `s₁ s₂`                            | `.seq`                               | `x_seq`, `x_seq_ret` |
| `if (c) a else b`, `if (c) a`      | `.cond`, `Stmt.when`                 | `x_cond_true/false`, `x_when_true/false` |
| `return;`, `return e;`             | `.ret`                               | `x_ret_none`, `x_ret_some` |
| `f(args);`, `x = f(args);`         | `.call`                              | `x_call_none`, `x_call_some` |
| `for (i = 0; i < n; ++i) body`     | `.forN`                              | `x_forN`, `forLoop_inv`, `forLoop_variant` |
| `x`, `p->f`, `db->f`, `g.f`, literals, NULL | `.rd`, `.lit`, `.null`      | `ev_var`, `ev_pf`, `ev_g`, `ev_glob`, `ev_lit_*`, `ev_null` |
| `a op b`, `!a`, `a && b`           | `.bin`, `.un`                        | `ev_bin`, `ev_un`, `ev_land_*` |
| `p != NULL`, `p == NULL`           | `evalBin .ne/.eq _ .null`            | `bin_ne_null_*`, `bin_eq_null_*` |
| u32/u64 `+`, `-` (wrapping)        | `evalBin .add/.sub`                  | `bin_add_*`, `bin_sub_*`, `u32_add_toNat`, ... |

## Calls

A call's meaning depends on the depth budget only through running out of it
(`execStmt_mono`: more budget, same answer). Function specifications are
therefore stated against `callAt p d` (`callFun` at an explicit budget `d`;
`callFun p = callAt p p.funs.length`), for every budget above the callee's
call depth, and the call rule `x_call_*` consumes such a spec inside a caller
whose body runs at `execStmt p d`. A call-free body runs the same under every
callee (`execStmt_of_forall`), so a leaf's specification holds at every
budget, `0` included.

## Loops

`forLoop_inv`: an invariant indexed by the iteration, each iteration either
continues (re-establishing it) or returns (establishing the postcondition),
and the postcondition at exhaustion. `forLoop_variant`: the containers'
form, where the loop never exhausts its bound (`cnt + 1`) because a measure
below the bound strictly decreases on every non-returning iteration; the
loop then ends by `return`.
-/

namespace Amcc.Logic

open CSubset

/-- The frame fact for the database parameter, `loc.get? "db" = some (ptr db)`,
on a concrete frame: the record heap's `db` reduced through its updates (the
`db_simp` lemmas, `Amcc/Logic/DbSimp.lean`) and in every branch of a conditional
(`split`), then `rfl`. -/
syntax "db_rfl" : tactic
macro_rules
  | `(tactic| db_rfl) => `(tactic| ((repeat' split) <;> (try simp only [db_simp]) <;> rfl))

/-! ## Field-level memory access -/

/-- Field `f` of a struct value. -/
def getF (v : Value) (f : Ident) : Option Value := v.getStep (.fld f)

/-- Set field `f` of a struct value (anything else is left alone). -/
def setF : Value → Ident → Value → Value
  | .strct fs, f, w => .strct (Env.set fs f w)
  | v, _, _ => v

/-- Field `f` of heap block `b`. -/
def rdB (m : Mem) (b : Nat) (f : Ident) : Option Value := (m.hp.get? b).bind (getF · f)

/-- Write field `f` of heap block `b`. -/
def wrB (m : Mem) (b : Nat) (f : Ident) (w : Value) : Mem :=
  { m with hp := m.hp.set b (setF ((m.hp.get? b).getD .null) f w) }

/-- Field `f` of global `g`. -/
def rdG (m : Mem) (g f : Ident) : Option Value := (Env.get? m.glb g).bind (getF · f)

/-- Write field `f` of global `g`. -/
def wrG (m : Mem) (g f : Ident) (w : Value) : Mem :=
  { m with glb := Env.set m.glb g (setF ((Env.get? m.glb g).getD .null) f w) }

theorem getF_eq {v : Value} {f : Ident} {w : Value} (h : getF v f = some w) :
    ∃ fs, v = .strct fs ∧ Env.get? fs f = some w := by
  cases v <;> simp_all [getF, Value.getStep]

theorem rdB_eq {m : Mem} {b : Nat} {f : Ident} {w : Value} (h : rdB m b f = some w) :
    ∃ fs, m.hp.get? b = some (.strct fs) ∧ Env.get? fs f = some w := by
  unfold rdB at h
  cases hb : m.hp.get? b with
  | none => simp [hb] at h
  | some v =>
    rw [hb] at h
    obtain ⟨fs, rfl, hf⟩ := getF_eq h
    exact ⟨fs, rfl, hf⟩

theorem rdG_eq {m : Mem} {g f : Ident} {w : Value} (h : rdG m g f = some w) :
    ∃ fs, Env.get? m.glb g = some (.strct fs) ∧ Env.get? fs f = some w := by
  unfold rdG at h
  cases hb : Env.get? m.glb g with
  | none => simp [hb] at h
  | some v =>
    rw [hb] at h
    obtain ⟨fs, rfl, hf⟩ := getF_eq h
    exact ⟨fs, rfl, hf⟩

theorem getF_setF_self {v : Value} {f : Ident} {w : Value} (h : (getF v f).isSome) :
    getF (setF v f w) f = some w := by
  cases v with
  | strct fs =>
    simp only [getF, Value.getStep] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    simp [getF, setF, Value.getStep, Env.get?_set_self, ha]
  | _ => simp [getF, Value.getStep] at h

theorem getF_setF_ne (v : Value) {f g : Ident} (h : g ≠ f) (w : Value) :
    getF (setF v f w) g = getF v g := by
  cases v <;> simp [getF, setF, Value.getStep, Env.get?_set_ne _ h]

/-! ### Read over write -/

@[simp] theorem rdB_wrB_ne_fld (m : Mem) (b c : Nat) {f g : Ident} (h : g ≠ f) (w : Value) :
    rdB (wrB m b f w) c g = rdB m c g := by
  unfold rdB wrB
  by_cases hc : c = b
  · subst hc
    simp only [Heap.get?_set_self]
    cases hb : m.hp.get? c <;> simp [getF_setF_ne _ h]
  · simp only [Heap.get?_set_ne _ hc]

theorem rdB_wrB_ne_blk (m : Mem) {b c : Nat} (h : c ≠ b) (f g : Ident) (w : Value) :
    rdB (wrB m b f w) c g = rdB m c g := by
  unfold rdB wrB; simp only [Heap.get?_set_ne _ h]

theorem rdB_wrB_self {m : Mem} {b : Nat} {f : Ident} {w0 : Value} (h : rdB m b f = some w0)
    (w : Value) : rdB (wrB m b f w) b f = some w := by
  obtain ⟨fs, hb, hf⟩ := rdB_eq h
  unfold rdB wrB
  simp only [Heap.get?_set_self, hb, Option.map_some, Option.getD_some, Option.bind_some]
  exact getF_setF_self (by simp [getF, Value.getStep, hf])

@[simp] theorem rdB_wrG (m : Mem) (b : Nat) (g f f' : Ident) (w : Value) :
    rdB (wrG m g f w) b f' = rdB m b f' := rfl

@[simp] theorem rdG_wrB (m : Mem) (b : Nat) (g f f' : Ident) (w : Value) :
    rdG (wrB m b f w) g f' = rdG m g f' := rfl

@[simp] theorem rdG_wrG_ne_fld (m : Mem) (g g' : Ident) {f f' : Ident} (h : f' ≠ f) (w : Value) :
    rdG (wrG m g f w) g' f' = rdG m g' f' := by
  unfold rdG wrG
  by_cases hc : g' = g
  · subst hc
    simp only [Env.get?_set_self]
    cases hb : Env.get? m.glb g' <;> simp [getF_setF_ne _ h]
  · simp only [Env.get?_set_ne _ hc]

theorem rdG_wrG_self {m : Mem} {g f : Ident} {w0 : Value} (h : rdG m g f = some w0) (w : Value) :
    rdG (wrG m g f w) g f = some w := by
  obtain ⟨fs, hb, hf⟩ := rdG_eq h
  unfold rdG wrG
  simp only [Env.get?_set_self, hb, Option.map_some, Option.getD_some, Option.bind_some]
  exact getF_setF_self (by simp [getF, Value.getStep, hf])

@[simp] theorem wrB_next (m : Mem) (b : Nat) (f : Ident) (w : Value) : (wrB m b f w).next = m.next := rfl
@[simp] theorem wrG_next (m : Mem) (g f : Ident) (w : Value) : (wrG m g f w).next = m.next := rfl
@[simp] theorem wrB_glb (m : Mem) (b : Nat) (f : Ident) (w : Value) : (wrB m b f w).glb = m.glb := rfl
@[simp] theorem wrG_hp (m : Mem) (g f : Ident) (w : Value) : (wrG m g f w).hp = m.hp := rfl
@[simp] theorem wrB_ro (m : Mem) (b : Nat) (f : Ident) (w : Value) : (wrB m b f w).ro = m.ro := rfl
@[simp] theorem wrG_ro (m : Mem) (g f : Ident) (w : Value) : (wrG m g f w).ro = m.ro := rfl

/-- Field `f` of read-only global `g`. -/
def rdRo (m : Mem) (g f : Ident) : Option Value := (Env.get? m.ro g).bind (getF · f)

theorem rdRo_eq {m : Mem} {g f : Ident} {w : Value} (h : rdRo m g f = some w) :
    ∃ fs, Env.get? m.ro g = some (.strct fs) ∧ Env.get? fs f = some w := by
  unfold rdRo at h
  cases hb : Env.get? m.ro g with
  | none => simp [hb] at h
  | some v =>
    rw [hb] at h
    obtain ⟨fs, rfl, hf⟩ := getF_eq h
    exact ⟨fs, rfl, hf⟩

@[simp] theorem rdRo_wrB (m : Mem) (b : Nat) (g f f' : Ident) (w : Value) :
    rdRo (wrB m b f w) g f' = rdRo m g f' := rfl

@[simp] theorem rdRo_wrG (m : Mem) (g g' f f' : Ident) (w : Value) :
    rdRo (wrG m g f w) g' f' = rdRo m g' f' := rfl

theorem rdRo_of_ro_eq {m m' : Mem} (h : m'.ro = m.ro) (g f : Ident) :
    rdRo m' g f = rdRo m g f := by
  unfold rdRo; rw [h]

/-! ## Expressions -/

section expr
variable {m : Mem} {loc : Env}

@[simp] theorem ev_null (t : Ty) : evalExpr (m.toStore loc) (.null t) = .ok .null := rfl
@[simp] theorem ev_lit_u8 (a : UInt8) : evalExpr (m.toStore loc) (.lit (.u8 a)) = .ok (.u8 a) := rfl
@[simp] theorem ev_lit_u32 (a : UInt32) : evalExpr (m.toStore loc) (.lit (.u32 a)) = .ok (.u32 a) := rfl
@[simp] theorem ev_lit_u64 (a : UInt64) : evalExpr (m.toStore loc) (.lit (.u64 a)) = .ok (.u64 a) := rfl
@[simp] theorem ev_lit_bool (a : Bool) : evalExpr (m.toStore loc) (.lit (.bool a)) = .ok (.bool a) := rfl

theorem ev_var {x : Ident} {v : Value} (h : loc.get? x = some v) :
    evalExpr (m.toStore loc) (.rd (.var x)) = .ok v := by
  simp only [evalExpr, resolve, Store.getLocal, Mem.toStore, h, readLoc, bind, Except.bind]

theorem ev_pf {x f : Ident} {b : Nat} {w : Value} (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩))
    (hf : rdB m b f = some w) : evalExpr (m.toStore loc) (.rd (.fld (.deref x) f)) = .ok w := by
  obtain ⟨fs, hb, hfs⟩ := rdB_eq hf
  simp only [evalExpr, resolve, Store.getLocal, Mem.toStore, hx, Store.rootVal, hb, readLoc,
    Store.readPath, List.nil_append, Value.getPath, Value.getStep, hfs, bind, Except.bind]

theorem ev_glob {g f : Ident} {w : Value} (hf : rdG m g f = some w) :
    evalExpr (m.toStore loc) (.rd (.fld (.glob g) f)) = .ok w := by
  obtain ⟨fs, hb, hfs⟩ := rdG_eq hf
  simp only [evalExpr, resolve, Mem.toStore, hb, Store.rootVal, readLoc,
    Store.readPath, List.nil_append, Value.getPath, Value.getStep, hfs, bind, Except.bind]

theorem ev_ro {g f : Ident} {w : Value} (hng : Env.get? m.glb g = none) (hf : rdRo m g f = some w) :
    evalExpr (m.toStore loc) (.rd (.fld (.glob g) f)) = .ok w := by
  obtain ⟨fs, hb, hfs⟩ := rdRo_eq hf
  simp only [evalExpr, resolve, Mem.toStore, hng, hb, Store.rootVal, readLoc,
    Store.readPath, List.nil_append, Value.getPath, Value.getStep, hfs, bind, Except.bind]

/-- `db->f`, the database parameter's field: `ev_pf` with the frame fact last,
found by `rfl` on a concrete frame. -/
theorem ev_g {x f : Ident} {b : Nat} {w : Value} (hf : rdB m b f = some w)
    (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩) := by db_rfl) :
    evalExpr (m.toStore loc) (.rd (.fld (.deref x) f)) = .ok w := ev_pf hx hf

/-- A non-short-circuiting binary operator. -/
theorem ev_bin {o : BinOp} (h1 : o ≠ .land) (h2 : o ≠ .lor) {a b : Expr} {va vb : Value}
    (ha : evalExpr (m.toStore loc) a = .ok va) (hb : evalExpr (m.toStore loc) b = .ok vb) :
    evalExpr (m.toStore loc) (.bin o a b) = evalBin o va vb := by
  cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
    simp only [evalExpr, ha, hb, bind, Except.bind]

theorem ev_ne_null {x : Ident} {q : Value} (hx : loc.get? x = some q) (t : Ty) :
    evalExpr (m.toStore loc) (.bin .ne (.rd (.var x)) (.null t)) = evalBin .ne q .null :=
  ev_bin (by decide) (by decide) (ev_var hx) rfl

theorem ev_eq_null {x : Ident} {q : Value} (hx : loc.get? x = some q) (t : Ty) :
    evalExpr (m.toStore loc) (.bin .eq (.rd (.var x)) (.null t)) = evalBin .eq q .null :=
  ev_bin (by decide) (by decide) (ev_var hx) rfl

/-- `ev_bin` with the operator's result given, so no rewriting is needed. -/
theorem ev_bin_ok {o : BinOp} (h1 : o ≠ .land) (h2 : o ≠ .lor) {a b : Expr} {va vb w : Value}
    (ha : evalExpr (m.toStore loc) a = .ok va) (hb : evalExpr (m.toStore loc) b = .ok vb)
    (hw : evalBin o va vb = .ok w) : evalExpr (m.toStore loc) (.bin o a b) = .ok w := by
  rw [ev_bin h1 h2 ha hb, hw]

theorem ev_un {o : UnOp} {a : Expr} {va : Value} (ha : evalExpr (m.toStore loc) a = .ok va) :
    evalExpr (m.toStore loc) (.un o a) = evalUn o va := by
  simp only [evalExpr, ha, bind, Except.bind]

theorem ev_land_false {a b : Expr} (ha : evalExpr (m.toStore loc) a = .ok (.bool false)) :
    evalExpr (m.toStore loc) (.bin .land a b) = .ok (.bool false) := by
  simp only [evalExpr, ha, bind, Except.bind]

theorem ev_land_true {a b : Expr} {y : Bool} (ha : evalExpr (m.toStore loc) a = .ok (.bool true))
    (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .land a b) = .ok (.bool y) := by
  simp only [evalExpr, ha, hb, bind, Except.bind]

theorem ev_lnot {a : Expr} {y : Bool} (ha : evalExpr (m.toStore loc) a = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.un .lnot a) = .ok (.bool (!y)) := by
  simp only [evalExpr, ha, bind, Except.bind, evalUn]

end expr

/-! ### Operators on the values the templates compute with -/

@[simp] theorem bin_ne_null_null : evalBin .ne .null .null = .ok (.bool false) := rfl
@[simp] theorem bin_ne_ptr_null (q : Path) : evalBin .ne (.ptr q) .null = .ok (.bool true) := rfl
@[simp] theorem bin_eq_null_null : evalBin .eq .null .null = .ok (.bool true) := rfl
@[simp] theorem bin_eq_ptr_null (q : Path) : evalBin .eq (.ptr q) .null = .ok (.bool false) := rfl
@[simp] theorem bin_eq_ptr_ptr (q r : Path) : evalBin .eq (.ptr q) (.ptr r) = .ok (.bool (q == r)) := rfl
@[simp] theorem bin_add_u32 (a b : UInt32) : evalBin .add (.u32 a) (.u32 b) = .ok (.u32 (a + b)) := rfl
@[simp] theorem bin_sub_u32 (a b : UInt32) : evalBin .sub (.u32 a) (.u32 b) = .ok (.u32 (a - b)) := rfl
@[simp] theorem bin_add_u64 (a b : UInt64) : evalBin .add (.u64 a) (.u64 b) = .ok (.u64 (a + b)) := rfl
@[simp] theorem bin_sub_u64 (a b : UInt64) : evalBin .sub (.u64 a) (.u64 b) = .ok (.u64 (a - b)) := rfl
@[simp] theorem bin_lt_u64 (a b : UInt64) : evalBin .lt (.u64 a) (.u64 b) = .ok (.bool (decide (a < b))) := rfl
@[simp] theorem bin_eq_u64 (a b : UInt64) : evalBin .eq (.u64 a) (.u64 b) = .ok (.bool (a == b)) := rfl

/-- `u32` addition is exact below the wrap. -/
theorem u32_add_toNat {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt h

theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem u64_add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

/-! ## Statements -/

section stmt
variable {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}

theorem x_set_var {x : Ident} {e : Expr} {v w : Value} (hx : loc.get? x = some v)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.var x) e) (m.toStore loc) = .ok (m.toStore (loc.set x w), .normal) := by
  simp only [Mem.toStore] at he
  simp only [execAt, resolve, Store.getLocal, Mem.toStore, hx, he, writeLoc, Store.setLocal,
    bind, Except.bind]

theorem x_set_pf {x f : Ident} {b : Nat} {e : Expr} {w0 w : Value}
    (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩)) (hf : rdB m b f = some w0)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.fld (.deref x) f) e) (m.toStore loc)
      = .ok ((wrB m b f w).toStore loc, .normal) := by
  obtain ⟨fs, hb, hfs⟩ := rdB_eq hf
  simp only [Mem.toStore] at he
  simp only [execAt, resolve, Store.getLocal, Mem.toStore, hx, Store.rootVal, hb,
    Store.readPath, List.nil_append, Value.getPath, Value.getStep, hfs, he, writeLoc,
    Root.isRo, Bool.false_eq_true, if_false,
    Store.writePath, Value.setPath, Value.setStep, Option.isSome_some, if_true, Store.setRoot, wrB,
    Option.getD_some, setF, bind, Except.bind]

/-- `db->f = e;`, the database parameter's field: `x_set_pf` with the frame
fact last. -/
theorem x_set_g {x f : Ident} {b : Nat} {e : Expr} {w0 w : Value} (hf : rdB m b f = some w0)
    (he : evalExpr (m.toStore loc) e = .ok w)
    (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩) := by db_rfl) :
    execAt p c (.assign (.fld (.deref x) f) e) (m.toStore loc)
      = .ok ((wrB m b f w).toStore loc, .normal) := x_set_pf hx hf he

theorem x_set_glob {g f : Ident} {e : Expr} {w0 w : Value} (hf : rdG m g f = some w0)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.fld (.glob g) f) e) (m.toStore loc)
      = .ok ((wrG m g f w).toStore loc, .normal) := by
  obtain ⟨fs, hb, hfs⟩ := rdG_eq hf
  simp only [Mem.toStore] at he
  simp only [execAt, resolve, Mem.toStore, hb, Store.rootVal,
    Store.readPath, List.nil_append, Value.getPath, Value.getStep, hfs, he, writeLoc,
    Root.isRo, Bool.false_eq_true, if_false,
    Store.writePath, Value.setPath, Value.setStep, Option.isSome_some, if_true, Store.setRoot, wrG,
    Option.getD_some, setF, bind, Except.bind]

theorem x_seq {a b : Stmt} {σ σ₁ : Store} (ha : execAt p c a σ = .ok (σ₁, .normal)) :
    execAt p c (.seq a b) σ = execAt p c b σ₁ := by
  rw [execAt_seq', ha]; rfl

theorem x_seq_ret {a b : Stmt} {σ σ₁ : Store} {v : Option Value}
    (ha : execAt p c a σ = .ok (σ₁, .ret v)) :
    execAt p c (.seq a b) σ = .ok (σ₁, .ret v) := by
  rw [execAt_seq', ha]; rfl

@[simp] theorem x_block_nil (σ : Store) : execAt p c (Stmt.block []) σ = .ok (σ, .normal) := rfl

theorem x_block_cons {a : Stmt} {as : List Stmt} {σ σ₁ : Store}
    (ha : execAt p c a σ = .ok (σ₁, .normal)) :
    execAt p c (Stmt.block (a :: as)) σ = execAt p c (Stmt.block as) σ₁ := by
  rw [execAt_block_cons', x_seq ha]

theorem x_block_cons_ret {a : Stmt} {as : List Stmt} {σ σ₁ : Store} {v : Option Value}
    (ha : execAt p c a σ = .ok (σ₁, .ret v)) :
    execAt p c (Stmt.block (a :: as)) σ = .ok (σ₁, .ret v) := by
  rw [execAt_block_cons', x_seq_ret ha]

/-- Forward form of `x_block_cons`, for chaining with `refine x_step h ?_`. -/
theorem x_step {a : Stmt} {as : List Stmt} {σ σ₁ : Store} {r : Except Err (Store × Outcome)}
    (ha : execAt p c a σ = .ok (σ₁, .normal)) (hr : execAt p c (Stmt.block as) σ₁ = r) :
    execAt p c (Stmt.block (a :: as)) σ = r := by
  rw [x_block_cons ha, hr]

/-- `x_step` in continuation form, for a goal that asks for some final
memory and frame satisfying `P`. -/
theorem ex_step {a : Stmt} {as : List Stmt} {σ σ₁ : Store} {P : Mem → Env → Prop}
    (ha : execAt p c a σ = .ok (σ₁, .normal))
    (k : ∃ m' loc', execAt p c (Stmt.block as) σ₁ = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (Stmt.block (a :: as)) σ = .ok (m'.toStore loc', .normal) ∧ P m' loc' := by
  obtain ⟨m', loc', h, hP⟩ := k
  exact ⟨m', loc', by rw [x_block_cons ha, h], hP⟩

/-- The end of a block. -/
theorem ex_nil {m : Mem} {loc : Env} {P : Mem → Env → Prop} (h : P m loc) :
    ∃ m' loc', execAt p c (Stmt.block []) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc' :=
  ⟨m, loc, rfl, h⟩

theorem x_seq_assoc {a b d : Stmt} {σ : Store} :
    execAt p c (.seq (.seq a b) d) σ = execAt p c (.seq a (.seq b d)) σ := by
  simp only [execAt_seq']
  cases h : execAt p c a σ with
  | error e => rfl
  | ok r =>
    obtain ⟨σ₁, o⟩ := r
    cases o <;> rfl

theorem x_seq_skip {a : Stmt} {σ : Store} : execAt p c (.seq a .skip) σ = execAt p c a σ := by
  rw [execAt_seq']
  cases h : execAt p c a σ with
  | error e => rfl
  | ok r =>
    obtain ⟨σ₁, o⟩ := r
    cases o <;> rfl

/-- A nested block runs as its statements spliced into the outer one. -/
theorem x_block_flatten : ∀ (ss : List Stmt) (as : List Stmt) (σ : Store),
    execAt p c (Stmt.block (Stmt.block ss :: as)) σ = execAt p c (Stmt.block (ss ++ as)) σ
  | [], as, σ => by rw [execAt_block_cons', x_seq (x_block_nil σ)]; rfl
  | [s], [], σ => by rw [execAt_block_cons']; exact x_seq_skip
  | [s], a :: as, σ => by rw [execAt_block_cons']; rfl
  | s :: s' :: ss, as, σ => by
    rw [execAt_block_cons', List.cons_append, execAt_block_cons']
    show execAt p c (.seq (.seq s (Stmt.block (s' :: ss))) (Stmt.block as)) σ = _
    rw [x_seq_assoc, execAt_seq', execAt_seq']
    cases h : execAt p c s σ with
    | error e => rfl
    | ok r =>
      obtain ⟨σ₁, o⟩ := r
      cases o with
      | normal =>
        simp only [bind, Except.bind]
        rw [← execAt_block_cons', x_block_flatten (s' :: ss) as σ₁]
      | ret v => rfl

theorem x_cond_true {e : Expr} {a b : Stmt} {σ : Store} (he : evalExpr σ e = .ok (.bool true)) :
    execAt p c (.cond e a b) σ = execAt p c a σ := by
  rw [execAt_cond', he]; rfl

theorem x_cond_false {e : Expr} {a b : Stmt} {σ : Store} (he : evalExpr σ e = .ok (.bool false)) :
    execAt p c (.cond e a b) σ = execAt p c b σ := by
  rw [execAt_cond', he]; rfl

theorem x_if_true {e : Expr} {a b : Stmt} {σ : Store} {r : Except Err (Store × Outcome)}
    (he : evalExpr σ e = .ok (.bool true)) (h : execAt p c a σ = r) :
    execAt p c (.cond e a b) σ = r := by rw [x_cond_true he, h]

theorem x_if_false {e : Expr} {a b : Stmt} {σ : Store} {r : Except Err (Store × Outcome)}
    (he : evalExpr σ e = .ok (.bool false)) (h : execAt p c b σ = r) :
    execAt p c (.cond e a b) σ = r := by rw [x_cond_false he, h]

/-- **A conditional as a join point.** Each branch runs to some memory and
frame satisfying `P`; so does the conditional. Used with `obtain`, this
keeps a symbolic execution linear: the branches are proved where they occur,
and what follows sees only `P`. -/
theorem x_ifb {m : Mem} {loc : Env} {e : Expr} {a b : Stmt} {β : Bool} {P : Mem → Env → Prop}
    (he : evalExpr (m.toStore loc) e = .ok (.bool β))
    (ht : β = true → ∃ m' loc', execAt p c a (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc')
    (hf : β = false → ∃ m' loc', execAt p c b (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (.cond e a b) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc' := by
  cases β with
  | true => obtain ⟨m', loc', h, hP⟩ := ht rfl; exact ⟨m', loc', by rw [x_cond_true he, h], hP⟩
  | false => obtain ⟨m', loc', h, hP⟩ := hf rfl; exact ⟨m', loc', by rw [x_cond_false he, h], hP⟩

/-- `Stmt.when` as a join point. -/
theorem x_whenb {m : Mem} {loc : Env} {e : Expr} {a : Stmt} {β : Bool} {P : Mem → Env → Prop}
    (he : evalExpr (m.toStore loc) e = .ok (.bool β))
    (ht : β = true → ∃ m' loc', execAt p c a (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc')
    (hf : β = false → P m loc) :
    ∃ m' loc', execAt p c (Stmt.when e a) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc' :=
  x_ifb he ht (fun h => ⟨m, loc, rfl, hf h⟩)

theorem x_when_true {e : Expr} {a : Stmt} {σ : Store} (he : evalExpr σ e = .ok (.bool true)) :
    execAt p c (Stmt.when e a) σ = execAt p c a σ := x_cond_true he

theorem x_when_false {e : Expr} {a : Stmt} {σ : Store} (he : evalExpr σ e = .ok (.bool false)) :
    execAt p c (Stmt.when e a) σ = .ok (σ, .normal) := by
  rw [Stmt.when, x_cond_false he]; rfl

/-- `if (c) { ss } ...` taken, as a step of a block: the branch's statements
continue the block. -/
theorem ex_if_true {m : Mem} {loc : Env} {e : Expr} {ss : List Stmt} {b : Stmt} {as : List Stmt}
    {P : Mem → Env → Prop} (he : evalExpr (m.toStore loc) e = .ok (.bool true))
    (k : ∃ m' loc', execAt p c (Stmt.block (ss ++ as)) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (Stmt.block (.cond e (Stmt.block ss) b :: as)) (m.toStore loc)
      = .ok (m'.toStore loc', .normal) ∧ P m' loc' := by
  obtain ⟨m', loc', h, hP⟩ := k
  refine ⟨m', loc', ?_, hP⟩
  rw [execAt_block_cons', execAt_seq', x_cond_true he, ← execAt_seq', ← execAt_block_cons',
    x_block_flatten, h]

theorem ex_if_false {m : Mem} {loc : Env} {e : Expr} {a : Stmt} {ss : List Stmt} {as : List Stmt}
    {P : Mem → Env → Prop} (he : evalExpr (m.toStore loc) e = .ok (.bool false))
    (k : ∃ m' loc', execAt p c (Stmt.block (ss ++ as)) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (Stmt.block (.cond e a (Stmt.block ss) :: as)) (m.toStore loc)
      = .ok (m'.toStore loc', .normal) ∧ P m' loc' := by
  obtain ⟨m', loc', h, hP⟩ := k
  refine ⟨m', loc', ?_, hP⟩
  rw [execAt_block_cons', execAt_seq', x_cond_false he, ← execAt_seq', ← execAt_block_cons',
    x_block_flatten, h]

theorem ex_when_true {m : Mem} {loc : Env} {e : Expr} {ss : List Stmt} {as : List Stmt}
    {P : Mem → Env → Prop} (he : evalExpr (m.toStore loc) e = .ok (.bool true))
    (k : ∃ m' loc', execAt p c (Stmt.block (ss ++ as)) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (Stmt.block (Stmt.when e (Stmt.block ss) :: as)) (m.toStore loc)
      = .ok (m'.toStore loc', .normal) ∧ P m' loc' := ex_if_true he k

theorem ex_when_false {m : Mem} {loc : Env} {e : Expr} {a : Stmt} {as : List Stmt}
    {P : Mem → Env → Prop} (he : evalExpr (m.toStore loc) e = .ok (.bool false))
    (k : ∃ m' loc', execAt p c (Stmt.block as) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧ P m' loc') :
    ∃ m' loc', execAt p c (Stmt.block (Stmt.when e a :: as)) (m.toStore loc)
      = .ok (m'.toStore loc', .normal) ∧ P m' loc' :=
  ex_step (x_when_false he) k

@[simp] theorem x_ret_none (σ : Store) : execAt p c (.ret none) σ = .ok (σ, .ret none) := rfl

theorem x_ret_some {e : Expr} {σ : Store} {v : Value} (he : evalExpr σ e = .ok v) :
    execAt p c (.ret (some e)) σ = .ok (σ, .ret (some v)) := by
  simp only [execAt, he, bind, Except.bind]

theorem x_forN {x : Ident} {b : Index} {body : Stmt} {σ : Store} {n : Nat}
    (hb : evalIndex σ b = .ok n) :
    execAt p c (.forN x b body) σ = forLoop (execAt p c body) x 0 n σ := by
  simp only [execAt, hb, bind, Except.bind]

theorem evalIndex_var {x : Ident} {k : UInt32} (hx : loc.get? x = some (.u32 k)) :
    evalIndex (m.toStore loc) (.var x) = .ok k.toNat := by
  simp only [evalIndex, Store.getLocal, Mem.toStore, hx]

end stmt

/-! ## Loops -/

/-- **The `forN` rule, with an invariant.** `I k σ` holds before iteration
`k`; an iteration either continues and re-establishes it, or returns and
establishes `Q`; `Q` also holds when the bound is exhausted. -/
theorem forLoop_inv (B : Store → Except Err (Store × Outcome)) (x : Ident)
    (I : Nat → Store → Prop) (Q : Store × Outcome → Prop) :
    ∀ (n i : Nat) (σ : Store),
    (∀ k σ, i ≤ k → k < i + n → I k σ →
      ∃ σ' o, B (σ.setLocal x (.u32 (UInt32.ofNat k))) = .ok (σ', o) ∧
        (o = .normal → I (k + 1) σ') ∧ (∀ v, o = .ret v → Q (σ', .ret v))) →
    (∀ σ, I (i + n) σ → Q (σ.setLocal x (.u32 (UInt32.ofNat (i + n))), .normal)) →
    I i σ → ∃ r, forLoop B x i n σ = .ok r ∧ Q r
  | 0, i, σ, _, hend, h0 => ⟨_, rfl, by simpa using hend σ (by simpa using h0)⟩
  | n + 1, i, σ, hstep, hend, h0 => by
    obtain ⟨σ', o, hB, hn, hr⟩ := hstep i σ (Nat.le_refl _) (by omega) h0
    cases o with
    | normal =>
      have := forLoop_inv B x I Q n (i + 1) σ'
        (fun k σ h1 h2 hk => hstep k σ (by omega) (by omega) hk)
        (fun σ hk => by
          have := hend σ (by rwa [show i + (n + 1) = i + 1 + n by omega])
          rwa [show i + (n + 1) = i + 1 + n by omega] at this)
        (hn rfl)
      obtain ⟨r, hr', hq⟩ := this
      exact ⟨r, by simp only [forLoop, hB, bind, Except.bind]; exact hr', hq⟩
    | ret v => exact ⟨_, by simp only [forLoop, hB, bind, Except.bind], hr v rfl⟩

/-- **The `forN` rule, with a variant and early return.** A measure `μ`
below the bound strictly decreases on every iteration that does not return,
so the bound is never exhausted: the loop ends by `return`, in `Q`. This is
the containers' loop shape (bound `cnt + 1`, measure a depth or size). -/
theorem forLoop_variant (B : Store → Except Err (Store × Outcome)) (x : Ident)
    (I : Store → Prop) (μ : Store → Nat) (Q : Store → Option Value → Prop)
    (hstep : ∀ k σ, I σ →
      ∃ σ' o, B (σ.setLocal x (.u32 (UInt32.ofNat k))) = .ok (σ', o) ∧
        ((o = .normal ∧ I σ' ∧ μ σ' < μ σ) ∨ ∃ v, o = .ret v ∧ Q σ' v))
    (i n : Nat) (σ : Store) (h0 : I σ) (hμ : μ σ < n) :
    ∃ σ' v, forLoop B x i n σ = .ok (σ', .ret v) ∧ Q σ' v := by
  have := forLoop_inv B x (fun k σ => I σ ∧ μ σ + k < i + n)
    (fun r => ∃ v, r.2 = .ret v ∧ Q r.1 v) n i σ
    (fun k σ _ _ hk => by
      obtain ⟨σ', o, hB, h⟩ := hstep k σ hk.1
      refine ⟨σ', o, hB, fun ho => ?_, fun v ho => ?_⟩
      · rcases h with ⟨_, hI, hlt⟩ | ⟨v, hv, _⟩
        · exact ⟨hI, by omega⟩
        · subst ho; cases hv
      · rcases h with ⟨hn, _, _⟩ | ⟨v', hv, hq⟩
        · subst ho; cases hn
        · subst ho; cases hv; exact ⟨_, rfl, hq⟩)
    (fun σ hk => absurd hk.2 (by omega))
    ⟨h0, by omega⟩
  obtain ⟨⟨σ', o⟩, hr, v, hv, hq⟩ := this
  simp only at hv hq
  subst hv
  exact ⟨σ', v, hr, hq⟩

/-! ## The depth budget -/

theorem forLoop_mono {B₁ B₂ : Store → Except Err (Store × Outcome)} {x : Ident}
    (hB : ∀ σ r, B₁ σ = .ok r → B₂ σ = .ok r) :
    ∀ (n i : Nat) (σ : Store) (r : Store × Outcome),
      forLoop B₁ x i n σ = .ok r → forLoop B₂ x i n σ = .ok r
  | 0, _, _, _, h => h
  | n + 1, i, σ, r, h => by
    simp only [forLoop, bind, Except.bind] at h ⊢
    cases h1 : B₁ (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error e => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      rw [hB _ _ h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact forLoop_mono hB n (i + 1) σ1 r h
      | ret v => exact h

theorem forLoopW_mono {B₁ B₂ : Store → Except Err (Store × Outcome)} {g : Expr} {x : Ident}
    (hB : ∀ σ r, B₁ σ = .ok r → B₂ σ = .ok r) :
    ∀ (n i : Nat) (σ : Store) (r : Store × Outcome),
      forLoopW B₁ g x i n σ = .ok r → forLoopW B₂ g x i n σ = .ok r
  | 0, _, _, _, h => h
  | n + 1, i, σ, r, h => by
    simp only [forLoopW, bind, Except.bind] at h ⊢
    cases hg : evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error e => rw [hg] at h; cases h
    | ok v =>
      rw [hg] at h
      simp only at h ⊢
      cases v with
      | bool y =>
        cases y with
        | false => exact h
        | true =>
          simp only at h ⊢
          cases h1 : B₁ (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error e => rw [h1] at h; cases h
          | ok r1 =>
            rw [h1] at h
            rw [hB _ _ h1]
            obtain ⟨σ1, o⟩ := r1
            cases o with
            | normal => exact forLoopW_mono hB n (i + 1) σ1 r h
            | ret v => exact h
      | _ => exact h

/-- Running a statement under a callee that succeeds wherever another one
does gives the same answer. -/
theorem execAt_mono {p : Program} {c₁ c₂ : Stmt → Store → Except Err (Store × Outcome)}
    (hc : ∀ s σ r, c₁ s σ = .ok r → c₂ s σ = .ok r) :
    ∀ (s : Stmt) (σ : Store) (r : Store × Outcome), execAt p c₁ s σ = .ok r → execAt p c₂ s σ = .ok r
  | .skip, _, _, h => h
  | .assign _ _, _, _, h => h
  | .ret none, _, _, h => h
  | .ret (some _), _, _, h => h
  | .host _ _ _, _, _, h => h
  | .alloc _ _ _, _, _, h => h
  | .free _ _, _, _, h => h
  | .seq a b, σ, r, h => by
    rw [execAt_seq'] at h ⊢
    cases h1 : execAt p c₁ a σ with
    | error e => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      rw [execAt_mono hc a σ r1 h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact execAt_mono hc b σ1 r h
      | ret v => exact h
  | .cond e a b, σ, r, h => by
    rw [execAt_cond'] at h ⊢
    cases h1 : evalExpr σ e with
    | error e => rw [h1] at h; cases h
    | ok v =>
      rw [h1] at h
      simp only [bind, Except.bind] at h ⊢
      cases v with
      | bool y => cases y with
        | true => exact execAt_mono hc a σ r h
        | false => exact execAt_mono hc b σ r h
      | _ => exact h
  | .forN x b body, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : evalIndex σ b with
    | error e => rw [h1] at h; cases h
    | ok n =>
      rw [h1] at h
      exact forLoop_mono (fun σ r h => execAt_mono hc body σ r h) n 0 σ r h
  | .forW x b g body, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : evalIndex σ b with
    | error e => rw [h1] at h; cases h
    | ok n =>
      rw [h1] at h
      exact forLoopW_mono (fun σ r h => execAt_mono hc body σ r h) n 0 σ r h
  | .call dst f args, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : lookupFun p f with
    | error e => rw [h1] at h; cases h
    | ok fd =>
      rw [h1] at h
      simp only at h ⊢
      cases h2 : List.mapM (evalExpr σ) args with
      | error e => rw [h2] at h; cases h
      | ok vs =>
        rw [h2] at h
        simp only at h ⊢
        cases h3 : buildFrame σ.toMem fd vs with
        | error e => rw [h3] at h; cases h
        | ok fr =>
          rw [h3] at h
          simp only at h ⊢
          cases h4 : c₁ fd.body (σ.toMem.toStore fr) with
          | error e => rw [h4] at h; cases h
          | ok r4 =>
            rw [h4] at h
            rw [hc _ _ _ h4]
            exact h

/-- **More budget, same answer.** -/
theorem execStmt_succ {p : Program} :
    ∀ (d : Nat) (s : Stmt) (σ : Store) (r : Store × Outcome),
      execStmt p d s σ = .ok r → execStmt p (d + 1) s σ = .ok r
  | 0, s, σ, r, h => execAt_mono (fun _ _ _ h => by cases h) s σ r h
  | d + 1, s, σ, r, h => execAt_mono (execStmt_succ d) s σ r h

theorem execStmt_mono {p : Program} {d d' : Nat} (hd : d ≤ d') {s : Stmt} {σ : Store}
    {r : Store × Outcome} (h : execStmt p d s σ = .ok r) : execStmt p d' s σ = .ok r := by
  induction hd with
  | refl => exact h
  | step _ ih => exact execStmt_succ _ _ _ _ ih

/-- A statement whose result does not depend on the callee (no calls, or
calls the proof does not reach) runs the same at every budget. -/
theorem execStmt_of_forall {p : Program} {s : Stmt} {σ : Store} {r : Except Err (Store × Outcome)}
    (h : ∀ c, execAt p c s σ = r) (d : Nat) : execStmt p d s σ = r := by
  cases d <;> exact h _

/-! ## Calls -/

/-- `callFun` at an explicit depth budget. -/
def callAt (p : Program) (d : Nat) (m : Mem) (f : Ident) (args : List Value) :
    Except Err (Mem × Option Value) := do
  let fd ← lookupFun p f
  let frame ← buildFrame m fd args
  let (σ, out) ← execStmt p d fd.body (m.toStore frame)
  match out with
  | .normal => .ok (σ.toMem, none)
  | .ret v => .ok (σ.toMem, v)

theorem callFun_eq_callAt (p : Program) (m : Mem) (f : Ident) (args : List Value) :
    callFun p m f args = callAt p p.funs.length m f args := rfl

theorem callAt_mono {p : Program} {d d' : Nat} (hd : d ≤ d') {m : Mem} {f : Ident}
    {args : List Value} {r : Mem × Option Value} (h : callAt p d m f args = .ok r) :
    callAt p d' m f args = .ok r := by
  simp only [callAt, bind, Except.bind] at h ⊢
  cases h1 : lookupFun p f with
  | error e => rw [h1] at h; cases h
  | ok fd =>
    rw [h1] at h
    simp only at h ⊢
    cases h2 : buildFrame m fd args with
    | error e => rw [h2] at h; cases h
    | ok fr =>
      rw [h2] at h
      simp only at h ⊢
      cases h3 : execStmt p d fd.body (m.toStore fr) with
      | error e => rw [h3] at h; cases h
      | ok r3 =>
        rw [h3] at h
        rw [execStmt_mono hd h3]
        exact h

theorem callFun_of_callAt {p : Program} {d : Nat} {m : Mem} {f : Ident}
    {args : List Value} {r : Mem × Option Value} (h : callAt p d m f args = .ok r)
    (hd : d ≤ p.funs.length := by decide) :
    callFun p m f args = .ok r :=
  callAt_mono hd h

/-- Entering a function: a body that finishes normally. -/
theorem callAt_normal {p : Program} {d : Nat} {m : Mem} {f : Ident} {args : List Value}
    {fd : FunDef} {frame : Env} {σ : Store} (hlk : lookupFun p f = .ok fd)
    (hfr : buildFrame m fd args = .ok frame)
    (hb : execStmt p d fd.body (m.toStore frame) = .ok (σ, .normal)) :
    callAt p d m f args = .ok (σ.toMem, none) := by
  simp only [callAt, hlk, hfr, hb, bind, Except.bind]

/-- Entering a function: a body that returns. -/
theorem callAt_ret {p : Program} {d : Nat} {m : Mem} {f : Ident} {args : List Value}
    {fd : FunDef} {frame : Env} {σ : Store} {v : Option Value} (hlk : lookupFun p f = .ok fd)
    (hfr : buildFrame m fd args = .ok frame)
    (hb : execStmt p d fd.body (m.toStore frame) = .ok (σ, .ret v)) :
    callAt p d m f args = .ok (σ.toMem, v) := by
  simp only [callAt, hlk, hfr, hb, bind, Except.bind]

/-- Entering a function whose body finishes normally under every callee
(a call-free body), at every budget. -/
theorem callAt_normal_of {p : Program} {m m' : Mem} {f : Ident} {args : List Value}
    {fd : FunDef} {frame loc' : Env} (hlk : lookupFun p f = .ok fd)
    (hfr : buildFrame m fd args = .ok frame)
    (hb : ∀ c, execAt p c fd.body (m.toStore frame) = .ok (m'.toStore loc', .normal)) (d : Nat) :
    callAt p d m f args = .ok (m', none) := by
  simp only [callAt, hlk, hfr, execStmt_of_forall hb d, bind, Except.bind]; rfl

/-- Entering a call-free function, with the body's result described by a
predicate: a body proof under an arbitrary callee gives the call's result at
every budget. -/
theorem callAt_of_exec {p : Program} {m : Mem} {f : Ident} {args : List Value}
    {fd : FunDef} {frame : Env} {P : Mem → Prop} (hlk : lookupFun p f = .ok fd)
    (hfr : buildFrame m fd args = .ok frame)
    (hb : ∀ c, ∃ m' loc', execAt p c fd.body (m.toStore frame) = .ok (m'.toStore loc', .normal) ∧ P m')
    (d : Nat) : ∃ m', callAt p d m f args = .ok (m', none) ∧ P m' := by
  cases d with
  | zero =>
    obtain ⟨m', loc', h, hP⟩ := hb (fun _ _ => .error .depth)
    exact ⟨m', callAt_normal (d := 0) hlk hfr h, hP⟩
  | succ d =>
    obtain ⟨m', loc', h, hP⟩ := hb (execStmt p d)
    exact ⟨m', callAt_normal (d := d + 1) hlk hfr h, hP⟩

theorem callAt_inv {p : Program} {d : Nat} {m m' : Mem} {f : Ident} {args : List Value}
    {r : Option Value} (h : callAt p d m f args = .ok (m', r)) :
    ∃ fd frame σ out, lookupFun p f = .ok fd ∧ buildFrame m fd args = .ok frame ∧
      execStmt p d fd.body (m.toStore frame) = .ok (σ, out) ∧ σ.toMem = m' ∧
      (match out with | .normal => r = none | .ret v => r = v) := by
  simp only [callAt, bind, Except.bind] at h
  cases h1 : lookupFun p f with
  | error e => rw [h1] at h; cases h
  | ok fd =>
    rw [h1] at h
    simp only at h
    cases h2 : buildFrame m fd args with
    | error e => rw [h2] at h; cases h
    | ok fr =>
      rw [h2] at h
      simp only at h
      cases h3 : execStmt p d fd.body (m.toStore fr) with
      | error e => rw [h3] at h; cases h
      | ok r3 =>
        rw [h3] at h
        obtain ⟨σ, out⟩ := r3
        cases out with
        | normal =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨fd, fr, σ, .normal, by first | rfl | assumption, by first | rfl | assumption, h3, h.1, h.2.symm⟩
        | ret v =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨fd, fr, σ, .ret v, by first | rfl | assumption, by first | rfl | assumption, h3, h.1, h.2.symm⟩

/-- **Frame theorem for read-only globals at `callAt` level:** calling any
function at any depth budget preserves `Mem.ro`. -/
theorem callAt_ro {p : Program} {d : Nat} {m m' : Mem} {f : Ident} {args : List Value}
    {r : Option Value} (h : callAt p d m f args = .ok (m', r)) :
    m'.ro = m.ro := by
  obtain ⟨fd, fr, σ, out, _, _, h3, rfl, _⟩ := callAt_inv h
  exact execStmt_ro d fd.body (m.toStore fr) σ out h3

/-- **The call rule, no destination.** A caller whose body runs at budget
`d + 1` calls its callees at `d`; a callee specification at `d` gives the
memory after the call, and the caller's frame is restored. -/
theorem x_call_none {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {f : Ident}
    {args : List Expr} {vs : List Value} {r : Option Value}
    (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs) (hcall : callAt p d m f vs = .ok (m', r)) :
    execAt p (execStmt p d) (.call none f args) (m.toStore loc) = .ok (m'.toStore loc, .normal) := by
  obtain ⟨fd, fr, σ, out, h1, h2, h3, h4, _⟩ := callAt_inv hcall
  simp only [execAt, h1, hargs, Mem.toStore_toMem, h2, h3, h4, bind, Except.bind] <;> rfl

/-- **The call rule, with a destination local.** -/
theorem x_call_some {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {x f : Ident}
    {args : List Expr} {vs : List Value} {v v0 : Value} (hx : loc.get? x = some v0)
    (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hcall : callAt p d m f vs = .ok (m', some v)) :
    execAt p (execStmt p d) (.call (some x) f args) (m.toStore loc)
      = .ok (m'.toStore (loc.set x v), .normal) := by
  obtain ⟨fd, fr, σ, out, h1, h2, h3, h4, h5⟩ := callAt_inv hcall
  cases out with
  | normal => cases h5
  | ret w =>
    simp only at h5
    subst h5 h4
    simp only [execAt, h1, hargs, Mem.toStore_toMem, h2, h3, bind, Except.bind]
    simp only [writeLoc, Store.getLocal, Mem.toStore, hx, Store.setLocal] <;> rfl

theorem mapM_evalExpr_cons {σ : Store} {e : Expr} {es : List Expr} {v : Value} {vs : List Value}
    (he : evalExpr σ e = .ok v) (hes : es.mapM (evalExpr σ) = .ok vs) :
    (e :: es).mapM (evalExpr σ) = .ok (v :: vs) := by
  simp [List.mapM_cons, he, hes, bind, Except.bind, pure, Except.pure]

@[simp] theorem mapM_evalExpr_nil {σ : Store} : ([] : List Expr).mapM (evalExpr σ) = .ok [] := rfl


/-! ## Allocation: `x = amcc_alloc…`, `amcc_free…` -/

section alloc
variable {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}

/-- A granted allocation: a fresh block at the counter, the local pointing at
it, the grant recorded. -/
theorem x_alloc_some {x : Ident} {t : Ty} {n : Option Index} {r : AllocReq} {v v0 : Value}
    (hx : loc.get? x = some v0) (hr : allocReq p (m.toStore loc) t n = .ok (r, v))
    (hg : m.al.grant m.ah r = true) :
    execAt p c (.alloc x t n) (m.toStore loc) =
      .ok (({ m with hp := (m.next, v) :: m.hp, next := m.next + 1, ah := .alloc r m.next :: m.ah } : Mem).toStore
        (loc.set x (.ptr ⟨.blk m.next, []⟩)), .normal) := by
  simp only [execAt, hr, bind, Except.bind]
  simp only [Mem.toStore] at hg ⊢
  rw [if_pos hg]
  simp only [Store.allocBlock, writeLoc, Store.getLocal, hx, Store.setLocal]

/-- A refused allocation: the local is `NULL`, the refusal recorded. -/
theorem x_alloc_none {x : Ident} {t : Ty} {n : Option Index} {r : AllocReq} {v v0 : Value}
    (hx : loc.get? x = some v0) (hr : allocReq p (m.toStore loc) t n = .ok (r, v))
    (hg : m.al.grant m.ah r = false) :
    execAt p c (.alloc x t n) (m.toStore loc) =
      .ok (({ m with ah := .refuse r :: m.ah } : Mem).toStore (loc.set x .null), .normal) := by
  simp only [execAt, hr, bind, Except.bind]
  simp only [Mem.toStore] at hg ⊢
  rw [if_neg (by simp [hg])]
  simp only [writeLoc, Store.getLocal, hx, Store.setLocal]

/-- A free of a live block: the block is gone, the free recorded. -/
theorem x_free {x : Ident} {t : Ty} {b : Nat} {w : Value}
    (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩)) (hb : m.hp.get? b = some w) :
    execAt p c (.free x t) (m.toStore loc) =
      .ok (({ m with hp := m.hp.filter (fun kv => !(kv.1 == b)), ah := .free b :: m.ah } : Mem).toStore loc,
        .normal) := by
  simp only [execAt, Store.getLocal, Mem.toStore, hx, hb, Store.freeBlock]

end alloc

@[simp] theorem bin_shr_u32 (a b : UInt32) (h : b < 32) :
    evalBin .shr (.u32 a) (.u32 b) = .ok (.u32 (a >>> b)) := by
  simp [evalBin, evalShr, h]

@[simp] theorem bin_shr_u64 (a b : UInt64) (h : b < 64) :
    evalBin .shr (.u64 a) (.u64 b) = .ok (.u64 (a >>> b)) := by
  simp [evalBin, evalShr, h]

@[simp] theorem bin_shl_u8 (a b : UInt8) (h : b < 8) :
    evalBin .shl (.u8 a) (.u8 b) = .ok (.u8 (a <<< b)) := by
  simp [evalBin, evalShl, h]

@[simp] theorem bin_shl_u32 (a b : UInt32) (h : b < 32) :
    evalBin .shl (.u32 a) (.u32 b) = .ok (.u32 (a <<< b)) := by
  simp [evalBin, evalShl, h]

@[simp] theorem bin_shl_u64 (a b : UInt64) (h : b < 64) :
    evalBin .shl (.u64 a) (.u64 b) = .ok (.u64 (a <<< b)) := by
  simp [evalBin, evalShl, h]

/-! ## Arrays in heap blocks: `(*t)[i]`

The order index's table is a heap block holding an array; a pointer local `t`
holds the block's path, and `(*t)[i]` reads or writes element `i` (a `u32`
local), checked against the array's actual length. -/

section arr
variable {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}

/-- Write element `n` of the array in block `b`. -/
def wrA (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) : Mem :=
  { m with hp := m.hp.set b (.arr (vs.set n w)) }

theorem ev_idx {t i : Ident} {b : Nat} {k : UInt32} {vs : List Value} {w : Value}
    (ht : loc.get? t = some (.ptr ⟨.blk b, []⟩)) (hi : loc.get? i = some (.u32 k))
    (hb : m.hp.get? b = some (.arr vs)) (hw : vs[k.toNat]? = some w) :
    evalExpr (m.toStore loc) (.rd (.idx (.deref t) (.var i))) = .ok w := by
  have hl : k.toNat < vs.length := (List.getElem?_eq_some_iff.mp hw).1
  simp only [evalExpr, resolve, evalIndex, Store.getLocal, Mem.toStore, ht, hi, Store.rootVal, hb,
    Store.readPath, Value.getPath, hl, if_true, readLoc, List.nil_append, Value.getStep, hw,
    bind, Except.bind]

theorem x_set_idx {t i : Ident} {b : Nat} {k : UInt32} {vs : List Value} {e : Expr} {w : Value}
    (ht : loc.get? t = some (.ptr ⟨.blk b, []⟩)) (hi : loc.get? i = some (.u32 k))
    (hb : m.hp.get? b = some (.arr vs)) (hl : k.toNat < vs.length)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.idx (.deref t) (.var i)) e) (m.toStore loc)
      = .ok ((wrA m b vs k.toNat w).toStore loc, .normal) := by
  simp only [Mem.toStore] at he
  simp only [execAt, resolve, evalIndex, Store.getLocal, Mem.toStore, ht, hi, Store.rootVal, hb,
    Store.readPath, Value.getPath, hl, if_true, List.nil_append, he, writeLoc,
    Root.isRo, Bool.false_eq_true, if_false, Store.writePath,
    Value.setPath, Value.getStep, Value.setStep, Store.setRoot, wrA, bind, Except.bind,
    List.getElem?_eq_getElem hl]

@[simp] theorem wrA_glb (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) :
    (wrA m b vs n w).glb = m.glb := rfl
@[simp] theorem wrA_next (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) :
    (wrA m b vs n w).next = m.next := rfl
@[simp] theorem wrA_ro (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) :
    (wrA m b vs n w).ro = m.ro := rfl

theorem rdB_wrA_ne (m : Mem) {b c : Nat} (h : c ≠ b) (vs : List Value) (n : Nat) (w : Value)
    (f : Ident) : rdB (wrA m b vs n w) c f = rdB m c f := by
  unfold rdB wrA; simp only [Heap.get?_set_ne _ h]

@[simp] theorem rdG_wrA (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) (g f : Ident) :
    rdG (wrA m b vs n w) g f = rdG m g f := rfl

@[simp] theorem rdRo_wrA (m : Mem) (b : Nat) (vs : List Value) (n : Nat) (w : Value) (g f : Ident) :
    rdRo (wrA m b vs n w) g f = rdRo m g f := rfl

@[simp] theorem bin_band_u32 (a b : UInt32) : evalBin .band (.u32 a) (.u32 b) = .ok (.u32 (a &&& b)) := rfl
@[simp] theorem bin_le_u32 (a b : UInt32) : evalBin .le (.u32 a) (.u32 b) = .ok (.bool (decide (a ≤ b))) := rfl

/-- Masking by `2^k - 1` is the remainder by `2^k`. -/
theorem u32_band_mask {a mk : UInt32} {k : Nat} (h : mk.toNat + 1 = 2 ^ k) :
    (a &&& mk).toNat = a.toNat % 2 ^ k := by
  rw [UInt32.toNat_and]
  have : mk.toNat = 2 ^ k - 1 := by omega
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

end arr

end Amcc.Logic
