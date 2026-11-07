import Amcc.Templates.Smallstr
import Amcc.Templates.Varlen
import Amcc.Gen.SsimLib

/-!
# A row as one ssim line (card `ssim-read`)

For a ctype `C` with a `dmmeta.cfmt` record, `amc` generates
`C_ReadStrptrMaybe` (a line `C  f:v  g:w …` into a row), `C_ReadFieldMaybe`
(one attribute, by name), a reader per field, and `C_Print` (the row as such a
line). This module emits them as CSubset `FunDef`s over the ctype's readable
fields (`Fld`): `Val`/`Pkey` scalars `u8`, `u32`, `u64`, `i64` (stored as
`u64`), `bool`, and `rpascal` `Smallstr`s.

The functions call the span library (`span_parse_*`, `span_find_byte`), the
ssim library (`Gen/SsimLib.lean`) and the strings' `Init`/`SetStrptr`.
Names in the line are compared byte by byte in one expression (CSubset has
no string constants); the line is written byte by byte into the caller's
`uint8_t (*out)[1024]`.
-/

namespace Templates
namespace Ssim

open CSubset
open Amcc.Gen.SsimLib (lineTy putAt)

/-- What a field holds, for reading and printing. -/
inductive Kind where
  | u8 | u32 | u64 | i64 | bool
  /-- An `rpascal` string of capacity `n`. -/
  | str (n : Nat)
  /-- card `ssim-arrays`: a `Varlen` tail of bytes of capacity `n` (the
  array and its `u32` count `n_f`), read and printed as a string. -/
  | tail (n : Nat)
  /-- card `ssim-arrays`: a fixed `Inlary` of `n` bytes (`uint8_t a[n]`, no
  count), read and printed as a string of all `n` bytes. -/
  | fixed (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A readable field: its name in the line, its C name, its kind. -/
structure Fld where
  name : List UInt8
  c    : Ident
  kind : Kind
  deriving DecidableEq, Repr, Inhabited

/-- The C names. -/
structure Names where
  readStrptr : Ident
  readField  : Ident
  print      : Ident
  deriving DecidableEq, Repr, Inhabited

def names (owner : Ident) : Names where
  readStrptr := owner ++ "_ReadStrptrMaybe"
  readField  := owner ++ "_ReadFieldMaybe"
  print      := owner ++ "_Print"

/-- `C_f_ReadStrptrMaybe`; for a `Varlen` tail `C_f_ReadSsimMaybe` (card
`ssim-arrays`: the tail's own `ReadStrptrMaybe` is the unchecked setter). -/
def fieldReadName (owner : Ident) (f : Fld) : Ident :=
  match f.kind with
  | .tail _ => owner ++ "_" ++ f.c ++ "_ReadSsimMaybe"
  | _ => owner ++ "_" ++ f.c ++ "_ReadStrptrMaybe"

private def rv (x : Ident) : Expr := .rd (.var x)
private def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e
private def u8l (n : Nat) : Expr := .lit (.u8 (UInt8.ofNat n))
private def u32l (n : Nat) : Expr := .lit (.u32 (UInt32.ofNat n))
private def spanL (x : Ident) : LocalDef := { name := x, ty := .span, init := rv "s" }

/-- `row-><x>` -/
def rowFld (x : Ident) : LVal := .fld (.deref "row") x

/-- `e.p[k] == b0 && e.p[k+1] == b1 && …` -/
def bytesAre (e : Expr) : List UInt8 → Nat → Expr
  | [], _ => .lit (.bool true)
  | b :: bs, k => .bin .land (.bin .eq (.spanAt e (u32l k)) (.lit (.u8 b))) (bytesAre e bs (k + 1))

/-- `e` is the span of exactly the bytes `bs`. -/
def isBytes (e : Expr) (bs : List UInt8) : Expr :=
  .bin .land (.bin .eq (.spanLen e) (u32l bs.length)) (bytesAre e bs 0)

/-- `""` or `''`: the empty value, quoted as `amc` prints it. -/
def emptyQuoted (e : Expr) : Expr :=
  .bin .lor (isBytes e [34, 34]) (isBytes e [39, 39])

/-! ## The field readers -/

/-- A parsed number into the field, checked against `lim` when narrower
than `u64`, converted to the field's type `t`. -/
def numBody (f : Fld) (okFn valFn : Ident) (lim : Option Nat) (t : ScalarTy) : List Stmt :=
  let store := Stmt.assign (rowFld f.c) (if t == .u64 then rv "_v" else .cast t (rv "_v"))
  [ .call (some "_ok") okFn [rv "s"],
    .cond (rv "_ok") (Stmt.block (.call (some "_v") valFn [rv "s"] ::
      match lim with
      | none => [store]
      | some l => [setv "_ok" (.bin .le (rv "_v") (.lit (.u64 (UInt64.ofNat l)))),
                   .cond (rv "_ok") store .skip])) .skip,
    .ret (some (rv "_ok")) ]

/-- `bool`: one byte, `Y`/`1` or `N`/`0`. -/
def boolBody (f : Fld) : List Stmt :=
  let c := rv "_c"
  let is (n : Nat) := Expr.bin .eq c (u8l n)
  [ setv "_ok" (.lit (.bool false)),
    .cond (.bin .eq (.spanLen (rv "s")) (u32l 1)) (Stmt.block [
      setv "_c" (.spanAt (rv "s") (u32l 0)),
      .cond (.bin .lor (is 89) (is 49))
        (Stmt.block [.assign (rowFld f.c) (.lit (.bool true)), setv "_ok" (.lit (.bool true))])
        (.cond (.bin .lor (is 78) (is 48))
          (Stmt.block [.assign (rowFld f.c) (.lit (.bool false)), setv "_ok" (.lit (.bool true))])
          .skip)]) .skip,
    .ret (some (rv "_ok")) ]

/-- A string: at most `n` bytes, every one quote-safe, then `SetStrptr`. -/
def strBody (owner : Ident) (f : Fld) (n : Nat) : List Stmt :=
  [ setv "_ok" (.bin .le (.spanLen (rv "s")) (u32l n)),
    .cond (rv "_ok") (Stmt.block [
      .call (some "_u") "ssim_find_unsafe" [rv "s"],
      setv "_ok" (.bin .eq (rv "_u") (.spanLen (rv "s"))),
      .cond (rv "_ok")
        (.call none (Templates.Smallstr.names owner f.c).setStrptr [rv "row", rv "s"]) .skip])
      .skip,
    .ret (some (rv "_ok")) ]

/-! ### card `ssim-arrays`: a `Varlen` tail -/

/-- The tail's count, `row->n_f`. -/
def tailCnt (c : Ident) : LVal := rowFld (Templates.Varlen.names "" c).count

/-- The largest length the tail reader accepts, as a `u32` literal: the
capacity, or every `u32` length when the capacity is larger. -/
def tailLim (n : Nat) : Nat := min n 4294967295

/-- A tail: at most `n` bytes, every one quote-safe, then copied forward and
counted (`Varlen`'s `ReadStrptrMaybe`, inline). -/
def tailBody (f : Fld) (n : Nat) : List Stmt :=
  [ setv "_ok" (.bin .le (.spanLen (rv "s")) (u32l (tailLim n))),
    .cond (rv "_ok") (Stmt.block [
      .call (some "_u") "ssim_find_unsafe" [rv "s"],
      setv "_ok" (.bin .eq (rv "_u") (.spanLen (rv "s"))),
      .cond (rv "_ok") (Stmt.block [
        setv "_n" (.spanLen (rv "s")),
        .forN "_i" (.var "_n") (Stmt.block [
          .assign (.idx (rowFld f.c) (.var "_i")) (.spanAt (rv "s") (rv "_i"))]),
        .assign (tailCnt f.c) (rv "_n")]) .skip])
      .skip,
    .ret (some (rv "_ok")) ]

/-- A fixed byte array: at most `n` bytes, every one quote-safe, then the
array is the bytes and zeros after them (one forward loop over the array). -/
def fixedBody (f : Fld) (n : Nat) : List Stmt :=
  [ setv "_ok" (.bin .le (.spanLen (rv "s")) (u32l (tailLim n))),
    .cond (rv "_ok") (Stmt.block [
      .call (some "_u") "ssim_find_unsafe" [rv "s"],
      setv "_ok" (.bin .eq (rv "_u") (.spanLen (rv "s"))),
      .cond (rv "_ok") (Stmt.block [
        setv "_n" (.spanLen (rv "s")),
        .forN "_i" (.lit n) (Stmt.block [
          .cond (.bin .lt (rv "_i") (rv "_n"))
            (.assign (.idx (rowFld f.c) (.var "_i")) (.spanAt (rv "s") (rv "_i")))
            (.assign (.idx (rowFld f.c) (.var "_i")) (u8l 0))])]) .skip])
      .skip,
    .ret (some (rv "_ok")) ]

/-- `bool C_f_ReadStrptrMaybe(C *row, amcc_span s)`: the value `s` into the
field; `false`, and nothing written, when `s` is not a value of its kind. -/
def fieldReadDef (owner : Ident) (f : Fld) : FunDef :=
  let base : List LocalDef := [LocalDef.zeroed "_ok" .bool]
  let (locals, body) : List LocalDef × List Stmt := match f.kind with
    | .u8   => (base ++ [LocalDef.zeroed "_v" .u64],
                numBody f "span_parse_u64_ok" "span_parse_u64" (some 255) .u8)
    | .u32  => (base ++ [LocalDef.zeroed "_v" .u64],
                numBody f "span_parse_u64_ok" "span_parse_u64" (some 4294967295) .u32)
    | .u64  => (base ++ [LocalDef.zeroed "_v" .u64],
                numBody f "span_parse_u64_ok" "span_parse_u64" none .u64)
    | .i64  => (base ++ [LocalDef.zeroed "_v" .u64],
                numBody f "span_parse_i64_ok" "span_parse_i64" none .u64)
    | .bool => (base ++ [LocalDef.zeroed "_c" .u8], boolBody f)
    | .str n => (base ++ [LocalDef.zeroed "_u" .u32], strBody owner f n)
    | .tail n => (base ++ [LocalDef.zeroed "_u" .u32, LocalDef.zeroed "_n" .u32,
                           LocalDef.zeroed "_i" .u32], tailBody f n)
    | .fixed n => (base ++ [LocalDef.zeroed "_u" .u32, LocalDef.zeroed "_n" .u32,
                            LocalDef.zeroed "_i" .u32], fixedBody f n)
  { name := fieldReadName owner f, params := [("row", .ptr (.strct owner)), ("s", .span)],
    ret := some (.scalar .bool), locals, body := Stmt.block body }

/-! ## The dispatch -/

/-- `if (name is f) { _r = C_f_ReadStrptrMaybe(row, val); return _r; }` -/
def dispatchArm (owner : Ident) (f : Fld) : Stmt :=
  .cond (isBytes (rv "name") f.name)
    (Stmt.block [.call (some "_r") (fieldReadName owner f) [rv "row", rv "val"],
      .ret (some (rv "_r"))]) .skip

/-- `bool C_ReadFieldMaybe(C *row, amcc_span name, amcc_span val)`: the field
named `name` reads `val`; `false` for an unknown name. -/
def readFieldDef (owner : Ident) (fs : List Fld) : FunDef :=
  { name := (names owner).readField,
    params := [("row", .ptr (.strct owner)), ("name", .span), ("val", .span)],
    ret := some (.scalar .bool), locals := [LocalDef.zeroed "_r" .bool],
    body := Stmt.block (fs.map (dispatchArm owner) ++ [.ret (some (.lit (.bool false)))]) }

/-! ## The line reader -/

/-- A field back to its default: zero, `false`, the empty string. -/
def resetStmt (owner : Ident) (f : Fld) : Stmt :=
  match f.kind with
  | .u8 => .assign (rowFld f.c) (.lit (.u8 0))
  | .u32 => .assign (rowFld f.c) (.lit (.u32 0))
  | .u64 | .i64 => .assign (rowFld f.c) (.lit (.u64 0))
  | .bool => .assign (rowFld f.c) (.lit (.bool false))
  | .str _ => .call none (Templates.Smallstr.names owner f.c).init [rv "row"]
  | .tail _ => .assign (tailCnt f.c) (.lit (.u32 0))
  -- card `ssim-arrays`: the array's own reader on an empty span zeroes it
  | .fixed _ => .call none (fieldReadName owner f) [rv "row", .spanOf (rowFld f.c) (u32l 0) (u32l 0)]

/-- `_t = amcc_span_sub(_t, _i, _t.n - _i);`: drop the first `_i` bytes. -/
def dropT (i : Ident) : Stmt :=
  setv "_t" (.spanSub (rv "_t") (rv i) (.bin .sub (.spanLen (rv "_t")) (rv i)))

def stop : List Stmt := [setv "_ok" (.lit (.bool false)), setv "_go" (.lit (.bool false))]

/-- One attribute: `name:value` up to the next whitespace. -/
def attrStep (owner : Ident) : List Stmt := [
  .call (some "_i") "ssim_skip_ws" [rv "_t"],
  dropT "_i",
  .cond (.bin .eq (.spanLen (rv "_t")) (u32l 0)) (setv "_go" (.lit (.bool false)))
    (Stmt.block [
      .call (some "_j") "ssim_find_ws" [rv "_t"],
      setv "_a" (.spanSub (rv "_t") (u32l 0) (rv "_j")),
      dropT "_j",
      .call (some "_c") "span_find_byte" [rv "_a", u8l 58],
      .cond (.bin .eq (rv "_c") (.spanLen (rv "_a"))) (Stmt.block stop) (Stmt.block [
        setv "_v" (.spanSub (rv "_a") (.bin .add (rv "_c") (u32l 1))
          (.bin .sub (.spanLen (rv "_a")) (.bin .add (rv "_c") (u32l 1)))),
        .cond (emptyQuoted (rv "_v")) (setv "_v" (.spanSub (rv "_v") (u32l 0) (u32l 0))) .skip,
        .call (some "_r") (names owner).readField
          [rv "row", .spanSub (rv "_a") (u32l 0) (rv "_c"), rv "_v"],
        .cond (rv "_r") .skip (Stmt.block stop)])])]

/-- `bool C_ReadStrptrMaybe(C *row, amcc_span s)`: the line `s`. A tag other
than `tag` returns `false` with the row untouched; otherwise every field is
reset to its default and the attributes are read in order, stopping at the
first that fails. -/
def readStrptrDef (owner : Ident) (tag : List UInt8) (fs : List Fld) : FunDef :=
  { name := (names owner).readStrptr,
    params := [("row", .ptr (.strct owner)), ("s", .span)],
    ret := some (.scalar .bool),
    locals := [LocalDef.zeroed "_i" .u32, LocalDef.zeroed "_j" .u32, LocalDef.zeroed "_c" .u32,
               LocalDef.zeroed "_n" .u32, LocalDef.zeroed "_k" .u32,
               spanL "_t", spanL "_a", spanL "_v",
               LocalDef.zeroed "_ok" .bool, LocalDef.zeroed "_go" .bool, LocalDef.zeroed "_r" .bool],
    body := Stmt.block ([
      .call (some "_i") "ssim_skip_ws" [rv "s"],
      setv "_t" (.spanSub (rv "s") (rv "_i") (.bin .sub (.spanLen (rv "s")) (rv "_i"))),
      .call (some "_j") "ssim_find_ws" [rv "_t"],
      setv "_a" (.spanSub (rv "_t") (u32l 0) (rv "_j")),
      .cond (isBytes (rv "_a") tag) .skip (.ret (some (.lit (.bool false)))),
      dropT "_j"] ++
      fs.map (resetStmt owner) ++ [
      setv "_ok" (.lit (.bool true)),
      setv "_go" (.lit (.bool true)),
      setv "_n" (.spanLen (rv "_t")),
      .forN "_k" (.var "_n") (Stmt.block [.cond (rv "_go") (Stmt.block (attrStep owner)) .skip]),
      .ret (some (rv "_ok"))]) }

/-! ## The printer -/

/-- `(*out)[_p] = b; _p = _p + 1;` for each byte. -/
def putBytes (bs : List UInt8) : List Stmt :=
  bs.flatMap (fun b => [putAt "_p" (.lit (.u8 b)), setv "_p" (.bin .add (rv "_p") (u32l 1))])

/-- The string field `c` as a span. -/
def strSpan (owner c : Ident) : Expr :=
  .spanOf (rowFld c) (u32l 0) (.cast .u32 (.rd (rowFld (Templates.Smallstr.names owner c).count)))

/-- The tail `c` as a span (card `ssim-arrays`). -/
def tailSpan (c : Ident) : Expr := .spanOf (rowFld c) (u32l 0) (.rd (tailCnt c))

/-- The fixed byte array `c` of `n` bytes as a span (card `ssim-arrays`). -/
def fixedSpan (c : Ident) (n : Nat) : Expr := .spanOf (rowFld c) (u32l 0) (u32l n)

/-- A string with a byte `amc` would quote: the row is not printed. -/
def unsafeCheck (owner : Ident) (f : Fld) : List Stmt :=
  match f.kind with
  | .str _ =>
    [ .call (some "_u") "ssim_find_unsafe" [strSpan owner f.c],
      .cond (.bin .ne (rv "_u")
          (.cast .u32 (.rd (rowFld (Templates.Smallstr.names owner f.c).count))))
        (.ret (some (u32l 0))) .skip ]
  | .tail _ =>
    [ .call (some "_u") "ssim_find_unsafe" [tailSpan f.c],
      .cond (.bin .ne (rv "_u") (.rd (tailCnt f.c))) (.ret (some (u32l 0))) .skip ]
  | .fixed n =>
    [ .call (some "_u") "ssim_find_unsafe" [fixedSpan f.c n],
      .cond (.bin .ne (rv "_u") (u32l n)) (.ret (some (u32l 0))) .skip ]
  | _ => []

/-- `  name:value` -/
def printField (owner : Ident) (f : Fld) : List Stmt :=
  putBytes ([32, 32] ++ f.name ++ [58]) ++
  match f.kind with
  | .u8 | .u32 => [.call (some "_p") "ssim_put_u64" [rv "out", rv "_p", .cast .u64 (.rd (rowFld f.c))]]
  | .u64 => [.call (some "_p") "ssim_put_u64" [rv "out", rv "_p", .rd (rowFld f.c)]]
  | .i64 => [.call (some "_p") "ssim_put_i64" [rv "out", rv "_p", .rd (rowFld f.c)]]
  | .bool => [putAt "_p" (.cond (.rd (rowFld f.c)) (u8l 89) (u8l 78)),
              setv "_p" (.bin .add (rv "_p") (u32l 1))]
  | .str _ => [.call (some "_p") "ssim_put_str" [rv "out", rv "_p", strSpan owner f.c]]
  | .tail _ => [.call (some "_p") "ssim_put_str" [rv "out", rv "_p", tailSpan f.c]]
  | .fixed n => [.call (some "_p") "ssim_put_str" [rv "out", rv "_p", fixedSpan f.c n]]

/-- `uint32_t C_Print(C *row, uint8_t (*out)[1024])`: the row as one line
from `(*out)[0]`, its length returned; `0`, when a string holds a byte `amc`
would quote. -/
def printDef (owner : Ident) (tag : List UInt8) (fs : List Fld) : FunDef :=
  { name := (names owner).print, params := [("row", .ptr (.strct owner)), ("out", lineTy)],
    ret := some (.scalar .u32), locals := [LocalDef.zeroed "_p" .u32, LocalDef.zeroed "_u" .u32],
    body := Stmt.block (fs.flatMap (unsafeCheck owner) ++ putBytes tag ++
      fs.flatMap (printField owner) ++ [.ret (some (rv "_p"))]) }

/-- The longest value of a kind, printed. -/
def maxWidth : Kind → Nat
  | .u8 => 3 | .u32 => 10 | .u64 => 20 | .i64 => 20 | .bool => 1
  | .str n => max n 2
  | .tail n => max n 2
  | .fixed n => max n 2

/-- The longest line. -/
def maxLine (tag : List UInt8) (fs : List Fld) : Nat :=
  tag.length + (fs.map (fun f => 3 + f.name.length + maxWidth f.kind)).sum

/-- Every function for one ctype, callees first. -/
def defsFor (owner : Ident) (tag : List UInt8) (fs : List Fld) : List FunDef :=
  fs.map (fieldReadDef owner) ++
  [readFieldDef owner fs, readStrptrDef owner tag fs, printDef owner tag fs]

/-! ## From the schema -/

open Dmmeta

/-- A field's kind, if it is readable: `none` for a field that is not data
(an index, a pool, a pointer); `some none` for data this card cannot read. -/
def kindOf (d : Db) (owner : Dmmeta.Ident) (f : Field) : Option (Option Kind) :=
  match f.reftype with
  | .Val | .Pkey =>
    some (match f.arg with
      | "u8" => some .u8 | "u32" => some .u32 | "u64" => some .u64
      | "i64" => some .i64 | "bool" => some .bool | _ => none)
  | .Smallstr =>
    some (match d.smallstr? owner f.name with
      | some (n, .rpascal, _, _) => some (.str n)
      | _ => none)
  -- card `ssim-arrays`: a tail of bytes reads and prints as a string
  | .Varlen =>
    some (if f.arg == "u8" || f.arg == "char"
      then some (.tail (Templates.Varlen.capOf d owner f.name)) else none)
  -- card `ssim-arrays`: a fixed byte array too (`arrayReject?` takes the rest)
  | .Inlary =>
    match d.attr? .inlary owner f.name with
    | some (.inlary _ n) => some (some (.fixed n))
    | _ => some none
  | _ => none

/-- card `ssim-arrays`: why an array field of a `cfmt` ctype cannot be
printed, if it cannot. `amc` rejects an `Inlary` of anything but bytes in a
`cfmt` ctype without a separator (`amc.inlary_not_printed`), and prints a
`Tary` whose elements have a `cfmt` one quoted tuple per element. -/
def arrayReject? (d : Db) (owner : Dmmeta.Ident) (f : Field) : Option String :=
  match f.reftype with
  | .Inlary =>
    if f.arg == "u8" || f.arg == "char" then
      match d.attr? .inlary owner f.name with
      | some (.inlary mn mx) =>
        if mn < mx then some s!"cfmt {owner}: Inlary {f.name} of bytes with min < max has no count in AMCC"
        else none
      | _ => none
    else some s!"cfmt {owner}: Inlary {f.name} of {f.arg} cannot be printed without a separator (amc.inlary_not_printed)"
  | .Tary =>
    if d.cfmts.contains f.arg then
      some s!"cfmt {owner}: Tary {f.name} of {f.arg} would print each element as a quoted tuple"
    else none
  | _ => none

/-- A `cfmt` ctype's readable fields, or why it cannot be read. -/
def fieldsOf (d : Db) (c : Ctype) : Except String (List Fld) :=
  c.fields.foldlM (fun acc f =>
    match arrayReject? d c.name f with
    | some e => .error e
    | none =>
    match kindOf d c.name f with
    | none => .ok acc
    | some none => .error s!"cfmt {c.name}: field {f.name} cannot be read or printed"
    | some (some k) => .ok (acc ++ [{ name := f.name.toUTF8.toList, c := mangle f.name, kind := k }]))
    []

/-- Every `cfmt` ctype's functions; an error for a ctype this card cannot
read or print. -/
def gen (d : Db) : Except String (List FunDef) := do
  let mut out := []
  for cn in d.cfmts do
    match d.find? cn with
    | none => throw s!"dmmeta.cfmt: ctype {cn} is not declared"
    | some c =>
      let fs ← fieldsOf d c
      let tag := cn.toUTF8.toList
      if maxLine tag fs > Amcc.Gen.SsimLib.lineLen then
        throw s!"cfmt {cn}: a line can exceed {Amcc.Gen.SsimLib.lineLen} bytes"
      out := out ++ defsFor (mangle cn) tag fs
  return out

end Ssim
end Templates
