import Amcc.Gen.Basic

/-!
# `Bitfld`: a run of bits inside an integer field (card `tier3-small`)

A `Bitfld` field (`dmmeta.bitfld field offset width srcfield`,
`cpp/amc/bitfld.cpp`) has no storage of its own: it names `width` bits at
`offset` inside an integer `Val` field of the same ctype, the source. `amc`
emits

* `Get(parent)`: `$Fldtype((src >> offset) & mask)`;
* `Set(parent, rhs)`: `src = (src & ~(mask << offset)) | (($valtype(rhs) & mask) << offset)`,

`mask = 2^width - 1`. CSubset has no shifts (C leaves a shift past the width
undefined), so the run is reached by `/ 2^offset` and `* 2^offset`, and
`~(mask << offset)` is the literal `keep`. The arithmetic is in the source
field's type; the checker keeps `offset + width` within its width, so
nothing wraps.
-/

namespace Amcc.Gen.Bitfld

open CSubset Amcc.Gen

/-- One `Bitfld`: the owner, the field, its source and the run. -/
structure Bf where
  c : FieldCtx
  /-- The source field's C name. -/
  src : Ident
  /-- The source field's type (`u8`, `u32`, `u64`). -/
  st : ScalarTy
  /-- The bitfield's own type. -/
  ft : ScalarTy
  off : Nat
  w : Nat
  deriving Repr, Inhabited, DecidableEq

variable (b : Bf)

/-- The source type's width. -/
def Bf.bits : Nat := Dmmeta.bitfldBits b.st

/-- `2^width - 1`. -/
def Bf.mask : Nat := 2 ^ b.w - 1
/-- `2^offset`. -/
def Bf.pw : Nat := 2 ^ b.off
/-- The bits outside the run, below the source's width. -/
def Bf.keep : Nat := (2 ^ b.bits - 1) ^^^ (b.mask * b.pw)

/-- The source field on the owner: `parent->src`. -/
def Bf.srcL : LVal := fx "parent" b.src

/-- `F Get()`: `(F)((src / P) & M)`. -/
def getDef : FunDef :=
  b.c.fnP "Get" [] (some (.scalar b.ft)) []
    [ret (.cast b.ft (.bin .band (.bin .div (.rd b.srcL) (litOf b.st b.pw)) (litOf b.st b.mask)))]

/-- `void Set(F rhs)`: `src = (src & K) | (((V)rhs & M) * P)`. -/
def setDef : FunDef :=
  b.c.fnP "Set" [("rhs", .scalar b.ft)] none []
    [set b.srcL (.bin .bor (.bin .band (.rd b.srcL) (litOf b.st b.keep))
      (.bin .mul (.bin .band (.cast b.st (rv "rhs")) (litOf b.st b.mask)) (litOf b.st b.pw)))]

def emit : Emit where
  funs := [getDef b, setDef b]

end Amcc.Gen.Bitfld
