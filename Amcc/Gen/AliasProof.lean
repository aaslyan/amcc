import Amcc.Gen.Alias
import Amcc.Gen.Calls
import Amcc.Logic.Ex

/-!
# `Alias`: the call specifications (card `t6a`)

An alias (`Amcc/Gen/Alias.lean`) reads and writes its source field: `Get`
returns what the source holds (`get_spec`), `Set(v)` writes `v` there and
nothing else (`set_spec`, `set_writes`), so `Get` after `Set(v)` is `v`
(`get_set`). Its reader is the source's: whatever the source's
`ReadStrptrMaybe` does at depth `d`, the alias's does at `d + 1`
(`readStrptrMaybe_spec`).
-/

namespace Amcc.Gen.Alias

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable (a : Al) {p : Program}

theorem glob_src {m : Mem} {o : Path} {w : Value} (hown : OwnerAt a.c o) (hw : rdP m o a.src = some w) :
    ∀ g, a.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

/-- **`Get()`**: what the source holds; memory unchanged. -/
theorem get_spec (hlk : lookupFun p (a.c.fn "Get") = .ok (getDef a))
    {m : Mem} {o : Path} (hown : OwnerAt a.c o) {w : Value} (hr : rdP m o a.src = some w) (d : Nat) :
    callAt p d m (a.c.fn "Get") (argsV a.c o) = .ok (m, some w) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := a.c) hown (glob_src a hown hr) (op := "Get")
    (r := some (.scalar a.t)) (body := [ret (.rd a.srcL)]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr) d

/-- **`Set(v)`**: the source now holds `v`. -/
theorem set_spec (hlk : lookupFun p (a.c.fn "Set") = .ok (setDef a))
    {m : Mem} {o : Path} (hown : OwnerAt a.c o) {w : Value} (hr : rdP m o a.src = some w) (v : Value) (d : Nat) :
    callAt p d m (a.c.fn "Set") (argsV a.c o ++ [v]) = .ok (wrP m o a.src v, none) := by
  have hfr : buildFrame m (setDef a) (argsV a.c o ++ [v]) =
      .ok (frameOf a.c o [("rhs", .scalar a.t)] [v] []) :=
    frame_fnP (ps := [("rhs", .scalar a.t)]) (vs := [v]) (ls := []) (op := "Set") (r := none)
      hown (glob_src a hown hr) rfl (by simp) rfl
  have hpar : (frameOf a.c o [("rhs", .scalar a.t)] [v] []).get? "parent" = some (.ptr o) := by
    frame_get hown
  have hrhs : (frameOf a.c o [("rhs", .scalar a.t)] [v] []).get? "rhs" = some v := by
    frame_get hown
  have hx : ∀ cc, execAt p cc (setDef a).body (m.toStore (frameOf a.c o [("rhs", .scalar a.t)] [v] [])) =
      .ok ((wrP m o a.src v).toStore (frameOf a.c o [("rhs", .scalar a.t)] [v] []), .normal) := fun _ =>
    x_set_pq hpar hr (ev_var hrhs)
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl

/-- `Set`'s footprint: the source field alone. -/
theorem set_writes (m : Mem) (o : Path) (v : Value) :
    PWrites (· = fldPath o a.src) m (wrP m o a.src v) :=
  (PWrites.refl (· = fldPath o a.src) m).wrP (q := o) (f := a.src) rfl v

/-- **`Get` after `Set(v)`** returns `v`. -/
theorem get_set (hlk : lookupFun p (a.c.fn "Get") = .ok (getDef a))
    {m : Mem} {o : Path} (hown : OwnerAt a.c o) {w : Value} (hr : rdP m o a.src = some w) (v : Value) (d : Nat) :
    callAt p d (wrP m o a.src v) (a.c.fn "Get") (argsV a.c o) = .ok (wrP m o a.src v, some v) :=
  get_spec a hlk hown (rdP_wrP_self (by rw [hr]; rfl) v) d

/-- **`ReadStrptrMaybe(row, s)`** is the source's reader: one call deeper,
the same memory and the same answer. -/
theorem readStrptrMaybe_spec (hlk : lookupFun p (a.c.fn "ReadStrptrMaybe") = .ok (readDef a))
    {m m' : Mem} {r s : Value} {v : Value} {d : Nat}
    (hsrc : callAt p d m (srcRead a) [r, s] = .ok (m', some v)) :
    callAt p (d + 1) m (a.c.fn "ReadStrptrMaybe") [r, s] = .ok (m', some v) := by
  obtain ⟨m1, r1, hc, hR⟩ := callAt_ex (d := d + 1) (R := fun m1 r1 => m1 = m' ∧ r1 = some v)
    (args := [r, s]) (fr := [("row", r), ("s", s), ("_ok", .bool false)]) hlk rfl rfl
    (ex_call_to (x := "_ok") rfl (args2 (ev_var rfl) (ev_var rfl)) hsrc
      (ex_ret (x_ret_some (ev_var (Env.get?_set_self _ _ _ ▸ rfl))) ⟨rfl, rfl⟩))
  rw [hc, hR.1, hR.2]

end Amcc.Gen.Alias
