import Amcc.Templates.Ssim
import Amcc.Gen.Basic

/-!
# `Fconst`: the named values of an integer field (card `t5a`)

`dmmeta.fconst fconst:<ctype>.<field>/<name> value:<n>` names a value of a
field (`cpp/amc/fconst.cpp`). `amc` emits the names as a C++ enum and, for a
field that is not a string or a bit set,

* `GetEnum(parent)`, `SetEnum(parent, rhs)`: the field, as the enum;
* `ToCstr(parent)`: the first name of the field's value, or `NULL`;
* `Print(parent, lhs)`: that name, or the number;
* `SetStrptrMaybe(parent, rhs)`: the value of the name `rhs`, and whether
  there was one (nothing written when not); `SetStrptr(parent, rhs, dflt)`:
  that, or `dflt`;
* `ReadStrptrMaybe(parent, rhs)`: a name, else the number (the field's own
  reader).

AMCC emits the names as `static const` constants in the header
(`Program.consts`) and the seven functions over a row pointer `row` (under
the root, the root's address). CSubset has no string constants, so
`ToCstr` and `Print` write into the caller's line `uint8_t (*out)[1024]`
from `pos`, as the ssim printers do, and return the position after what they
wrote: `ToCstr` returns `pos` when the value has no name (names are not
empty). The name compares are `isBytes`, the number is `ssim_put_u64` and
the ssim reader's `numBody`.
-/

namespace Amcc.Gen.Fconst

open CSubset Amcc.Gen
open Templates.Ssim (isBytes putBytes numBody Fld Kind fieldReadName)
open Amcc.Gen.SsimLib (lineTy)

/-- One field's constants: the owner struct, the field, its type, and the
names with their values, in file order. -/
structure Fc where
  owner : Ident
  fld : Ident
  ty : ScalarTy
  cs : List (List UInt8 × Nat)
  deriving Repr, Inhabited, DecidableEq

variable (f : Fc)

/-- `<Owner>_<field>_<op>`. -/
def Fc.fn (op : String) : Ident := s!"{f.owner}_{f.fld}_{op}"

/-- The field's width in bits. -/
def Fc.bits : Nat := Dmmeta.bitfldBits f.ty

/-- The largest value the field holds. -/
def Fc.lim : Nat := 2 ^ f.bits - 1

/-- `row->f` -/
def Fc.fL : LVal := .fld (.deref "row") f.fld

/-- The row pointer, the first parameter of every function. -/
def Fc.rowP : Ident × ValTy := ("row", .ptr (.strct f.owner))

/-- The reader's view of the field (`numBody` writes `row->f`). -/
def Fc.asFld : Fld := { name := [], c := f.fld, kind := .u64 }

private def u32l (n : Nat) : Expr := .lit (.u32 (UInt32.ofNat n))

/-- `T GetEnum(C *row)`: the field. -/
def getEnumDef : FunDef :=
  { name := f.fn "GetEnum", params := [f.rowP], ret := some (.scalar f.ty), locals := []
  , body := blk [ret (.rd f.fL)] }

/-- `void SetEnum(C *row, T rhs)`: the field becomes `rhs`. -/
def setEnumDef : FunDef :=
  { name := f.fn "SetEnum", params := [f.rowP, ("rhs", .scalar f.ty)], ret := none, locals := []
  , body := blk [set f.fL (rv "rhs")] }

/-- `if (row->f == K) { the name's bytes at _p; return _p; }` -/
def nameArm (c : List UInt8 × Nat) : Stmt :=
  when (eq (.rd f.fL) (litOf f.ty c.2)) (putBytes c.1 ++ [ret (rv "_p")])

/-- `uint32_t ToCstr(C *row, uint8_t (*out)[1024], uint32_t pos)`: the first
name of the field's value written at `pos`, the position after it returned;
`pos`, nothing written, when the value has none. -/
def toCstrDef : FunDef :=
  { name := f.fn "ToCstr", params := [f.rowP, ("out", lineTy), ("pos", .scalar .u32)]
  , ret := some (.scalar .u32), locals := [LocalDef.zeroed "_p" .u32]
  , body := blk ([set (lv "_p") (rv "pos")] ++ f.cs.map (nameArm f) ++ [ret (rv "pos")]) }

/-- The field as `ssim_put_u64`'s argument. -/
def Fc.asU64 : Expr := if f.ty == .u64 then .rd f.fL else .cast .u64 (.rd f.fL)

/-- `Print`'s body. -/
def printSS : List Stmt :=
  [ callTo "_p" (f.fn "ToCstr") [rv "row", rv "out", rv "pos"]
  , when (eq (rv "_p") (rv "pos")) [callTo "_p" "ssim_put_u64" [rv "out", rv "pos", f.asU64]]
  , ret (rv "_p") ]

/-- `uint32_t Print(C *row, uint8_t (*out)[1024], uint32_t pos)`: the name
(`ToCstr`), or the number in decimal; the position after it. -/
def printDef : FunDef :=
  { name := f.fn "Print", params := [f.rowP, ("out", lineTy), ("pos", .scalar .u32)]
  , ret := some (.scalar .u32), locals := [LocalDef.zeroed "_p" .u32]
  , body := blk (printSS f) }

/-- `if (s is the name) { row->f = K; return true; }` -/
def valArm (c : List UInt8 × Nat) : Stmt :=
  when (isBytes (rv "s") c.1) [set f.fL (litOf f.ty c.2), ret (bl true)]

/-- `bool SetStrptrMaybe(C *row, amcc_span s)`: the value of the first name
that is `s`, and `true`; `false`, nothing written, when none is. -/
def setStrptrMaybeDef : FunDef :=
  { name := f.fn "SetStrptrMaybe", params := [f.rowP, ("s", .span)], ret := some (.scalar .bool)
  , locals := [], body := blk (f.cs.map (valArm f) ++ [ret (bl false)]) }

/-- `SetStrptr`'s body. -/
def setStrptrSS : List Stmt :=
  [ callTo "_ok" (f.fn "SetStrptrMaybe") [rv "row", rv "s"]
  , when (lnot (rv "_ok")) [call (f.fn "SetEnum") [rv "row", rv "dflt"]] ]

/-- `void SetStrptr(C *row, amcc_span s, T dflt)`: `SetStrptrMaybe`, else
`SetEnum(dflt)`. -/
def setStrptrDef : FunDef :=
  { name := f.fn "SetStrptr", params := [f.rowP, ("s", .span), ("dflt", .scalar f.ty)], ret := none
  , locals := [LocalDef.zeroed "_ok" .bool]
  , body := blk (setStrptrSS f) }

/-- `bool ReadStrptrMaybe(C *row, amcc_span s)`: a name (`SetStrptrMaybe`),
else the number within the field's width (the ssim reader's `numBody`). -/
def readStrptrMaybeDef : FunDef :=
  { name := fieldReadName f.owner f.asFld, params := [f.rowP, ("s", .span)], ret := some (.scalar .bool)
  , locals := [LocalDef.zeroed "_ok" .bool, LocalDef.zeroed "_v" .u64]
  , body := blk ([ callTo "_ok" (f.fn "SetStrptrMaybe") [rv "row", rv "s"]
    , when (rv "_ok") [ret (rv "_ok")] ] ++
      numBody f.asFld "span_parse_u64_ok" "span_parse_u64" (if f.ty == .u64 then none else some f.lim) f.ty) }

/-- The functions, callees first. -/
def defs : List FunDef :=
  [getEnumDef f, setEnumDef f, toCstrDef f, printDef f, setStrptrMaybeDef f, setStrptrDef f,
   readStrptrMaybeDef f]

/-- The constants' C names: `<Owner>_<field>_<name>`. -/
def constName (c : List UInt8 × Nat) : Ident :=
  s!"{f.owner}_{f.fld}_{String.fromUTF8! (ByteArray.mk c.1.toArray)}"

/-- The constants, as the header's `static const`s. -/
def consts : List ConstDef :=
  f.cs.map (fun c => { name := constName f c, val := match f.ty with
    | .u8 => .u8 (UInt8.ofNat c.2) | .u32 => .u32 (UInt32.ofNat c.2)
    | .u64 => .u64 (UInt64.ofNat c.2) | .bool => .bool (c.2 != 0) })

/-! ## The model -/

/-- The first name of value `v`. -/
def nameOf (cs : List (List UInt8 × Nat)) (v : Nat) : Option (List UInt8) :=
  (cs.find? (fun c => c.2 == v)).map (·.1)

/-- The value of the first constant named `w`. -/
def valOf (cs : List (List UInt8 × Nat)) (w : List UInt8) : Option Nat :=
  (cs.find? (fun c => c.1 == w)).map (·.2)

/-- What `Print` writes: the name, or the number. -/
def printM (cs : List (List UInt8 × Nat)) (v : Nat) : List UInt8 :=
  (nameOf cs v).getD (Amcc.Gen.SsimLib.decStr v)

#guard nameOf [([98], 1), ([115], 2), ([120], 1)] 1 = some [98]
#guard valOf [([98], 1), ([115], 2)] [115] = some 2
#guard printM [([98], 1)] 7 = [55]

end Amcc.Gen.Fconst
