import Amcc.Gen.Basic

/-!
# `Alias`: a second name for a field (card `t6a`)

An `Alias` field (`dmmeta.falias field srcfield`, `cpp/amc/alias.cpp`) has
no storage: it names a scalar `Val` field of the same ctype and type, the
source. `amc` emits

* `Get(parent)`: `return parent.src;`
* `Set(parent, rhs)`: `parent.src = rhs;`
* `ReadStrptrMaybe(parent, in_str)`: the source field's reader.

The reader exists here when the source has one: when the owner is read from
an ssim line (`dmmeta.cfmt`, card `ssim-read`) and the source is one of its
readable fields. It calls the source's `<O>_<src>_ReadStrptrMaybe(row, s)`
and returns its answer, so it is emitted after the readers.
-/

namespace Amcc.Gen.Alias

open CSubset Amcc.Gen

/-- One alias: the owner and the alias's name, the source's C name, the type. -/
structure Al where
  c : FieldCtx
  src : Ident
  t : ScalarTy
  deriving Repr, Inhabited, DecidableEq

variable (a : Al)

/-- The source on the owner: `parent->src`. -/
def Al.srcL : LVal := fx "parent" a.src

/-- `T Get()`: the source. -/
def getDef : FunDef := a.c.fnP "Get" [] (some (.scalar a.t)) [] [ret (.rd a.srcL)]

/-- `void Set(T rhs)`: the source is `rhs`. -/
def setDef : FunDef := a.c.fnP "Set" [("rhs", .scalar a.t)] none [] [set a.srcL (rv "rhs")]

/-- The source's reader, `<O>_<src>_ReadStrptrMaybe`. -/
def srcRead : Ident := s!"{a.c.owner}_{a.src}_ReadStrptrMaybe"

/-- `bool ReadStrptrMaybe(O *row, amcc_span s)`: the source's reader. -/
def readDef : FunDef :=
  { name := a.c.fn "ReadStrptrMaybe", params := [("row", ptrT a.c.owner), ("s", .span)]
  , ret := some (.scalar .bool), locals := [LocalDef.zeroed "_ok" .bool]
  , body := blk [callTo "_ok" (srcRead a) [rv "row", rv "s"], ret (rv "_ok")] }

def emit : Emit where
  funs := [getDef a, setDef a]

end Amcc.Gen.Alias
