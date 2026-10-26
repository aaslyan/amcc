import Amcc.Gen.Seq
import Amcc.Gen.Calls
import Amcc.Logic.Ex

/-!
# `Ptr`: `Get` returns what `Set` stored, and `Set` writes only the field

A `Ptr` field (`Amcc/Gen/Seq.lean`) is a plain pointer stored on its row:
`Get` reads it, `Set` writes it, no ownership and no xref. The pointer may
name any row or be `NULL`; nothing about it is checked, which is `amc`'s
`Ptr` too.

* `get_spec`: `Get` returns the field and leaves memory as it was.
* `set_spec`: `Set(v)` is the one field write `wrP m o f v` — its footprint
  is the field alone (`set_writes`), so every other path reads as before.
* `get_set`: after `Set(v)`, `Get` returns `v`.
-/

namespace Amcc.Gen.Ptr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable {c : FieldCtx}

/-- Under the root, a readable field of the owner says the root global exists. -/
theorem glob_of {m : Mem} {o : Path} {w : Value} (hown : OwnerAt c o) (hw : rdP m o c.fld = some w) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

/-- **`Get()`**: the field's value; memory unchanged. -/
theorem get_spec {p : Program} (hlk : lookupFun p (c.fn "Get") = .ok (getDef c))
    {m : Mem} {o : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w) (d : Nat) :
    callAt p d m (c.fn "Get") (argsV c o) = .ok (m, some w) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (glob_of hown hw) (op := "Get") (r := some c.eT)
    (body := [ret (.rd (slot c))]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hw) d

/-- **`Set(v)`**: the field now holds `v`; nothing else is written. -/
theorem set_spec {p : Program} (hlk : lookupFun p (c.fn "Set") = .ok (setDef c))
    {m : Mem} {o : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w) (v : Value) (d : Nat) :
    callAt p d m (c.fn "Set") (argsV c o ++ [v]) = .ok (wrP m o c.fld v, none) := by
  have hfr : buildFrame m (setDef c) (argsV c o ++ [v]) = .ok (frameOf c o [("v", c.eT)] [v] []) :=
    frame_fnP (ps := [("v", c.eT)]) (vs := [v]) (ls := []) (op := "Set") (r := none)
    (body := [set (slot c) (rv "v")]) hown (glob_of hown hw) rfl (by simp) rfl
  have hpar : (frameOf c o [("v", c.eT)] [v] []).get? "parent" = some (.ptr o) := by frame_get hown
  have hv : (frameOf c o [("v", c.eT)] [v] []).get? "v" = some v := by frame_get hown
  have hx : ∀ cc, execAt p cc (setDef c).body (m.toStore (frameOf c o [("v", c.eT)] [v] [])) =
      .ok ((wrP m o c.fld v).toStore (frameOf c o [("v", c.eT)] [v] []), .normal) := fun cc =>
    x_set_pq hpar hw (ev_var hv)
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl

/-- `Set`'s footprint: the field alone. -/
theorem set_writes (m : Mem) (o : Path) (v : Value) :
    PWrites (· = fldPath o c.fld) m (wrP m o c.fld v) :=
  (PWrites.refl (· = fldPath o c.fld) m).wrP (q := o) (f := c.fld) rfl v

/-- **`Get` after `Set(v)`** returns `v`. -/
theorem get_set {p : Program} (hlk : lookupFun p (c.fn "Get") = .ok (getDef c))
    {m : Mem} {o : Path} (hown : OwnerAt c o) {w : Value} (hw : rdP m o c.fld = some w) (v : Value) (d : Nat) :
    callAt p d (wrP m o c.fld v) (c.fn "Get") (argsV c o) = .ok (wrP m o c.fld v, some v) :=
  get_spec hlk hown (rdP_wrP_self (by rw [hw]; rfl) v) d

end Amcc.Gen.Ptr
