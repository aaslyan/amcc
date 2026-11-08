import Amcc.Gen.Seq

/-!
# `Delptr`: a value owned through a pointer (card `t6a`)

A `Delptr` field (`cpp/amc/delptr.cpp`) is a private pointer `T *f` on its
owner to a value of type `T` (a scalar or a record) that the owner owns.
`amc` emits

* `Access(parent)`: the value, allocated (from the default pool) and
  constructed on first use; the process dies when memory runs out;
* `Delete(parent)`: the value destroyed and freed, the pointer `NULL`;
* `Init` (`NULL`) and `Uninit` (`Delete`): the owner's constructor and
  destructor.

Here `Access` returns the pointer (`amc`: a reference) and asks the program's
allocator for a row of `T` (`amcc_alloc`), which holds `T`'s zero; refused,
it traps `trapNoMem`, as `Tpool.Alloc` does. `Delete` frees the row
(`amcc_free`). A new owner is zero, so its pointer is `NULL` (`Init`); AMCC
runs no destructors, so the owner's `Delete` does not free the value
(`Uninit`): the client calls `Delete` first.
-/

namespace Amcc.Gen.Delptr

open CSubset Amcc.Gen

/-- One `Delptr`: the owner and the field, and the value's type. -/
structure Dp where
  c : FieldCtx
  t : Ty
  deriving Repr, Inhabited, DecidableEq

variable (q : Dp)

/-- The pointer type `T *`. -/
def Dp.pT : ValTy := .ptr q.t
/-- `NULL` of it. -/
def Dp.nl : Expr := .null q.t
/-- The pointer on the owner: `parent->f`. -/
def Dp.fL : LVal := fx "parent" q.c.fld
/-- The local `T *_r = NULL`. -/
def Dp.rL : LocalDef := { name := "_r", ty := q.pT, init := q.nl }

/-- `T *Access()`: the value, allocated on first use. -/
def accessDef : FunDef :=
  q.c.fnP "Access" [] (some q.pT) [q.rL]
    [ set (lv "_r") (.rd q.fL)
    , when (eq (rv "_r") q.nl)
        [ .alloc "_r" q.t none
        , when (eq (rv "_r") q.nl) [.trap trapNoMem]
        , set q.fL (rv "_r") ]
    , ret (rv "_r") ]

/-- `void Delete()`: the value freed, the pointer `NULL`. -/
def deleteDef : FunDef :=
  q.c.fnP "Delete" [] none [q.rL]
    [ set (lv "_r") (.rd q.fL)
    , when (ne (rv "_r") q.nl) [.free "_r" q.t, set q.fL q.nl] ]

def emit : Emit where
  ownerFields := [(q.c.fld, .ptr q.t)]
  funs := [accessDef q, deleteDef q]

end Amcc.Gen.Delptr
