import Amcc.Gen.Basic
import Amcc.Templates.Ssim

/-!
# `fdec`, `numstr`, `substr` (card `t5b`)

Three field attributes `amc` turns into functions over a field of the same
ctype; each takes the row (`row`, as a `Smallstr`'s functions do, the root
included).

**`dmmeta.fdec`** (`cpp/amc/fdec.cpp`): an integer field (`u32`, `u64`,
`i64`) holds a fixed-point decimal with `nplace` places, the value times
`S = 10^nplace`.

* `GetScale()`: `S`;
* `GetInt(row)`: the integer part, `f / S` (truncated toward zero for `i64`);
* `Print(row, out, pos)`: the decimal text at `pos` of the caller's line,
  `uint8_t (*out)[1024]` (as `C_Print`), returning the position after it: a
  `-`, the integer part (`ssim_put_u64`), then `.` and the fraction, all
  `nplace` digits (`fixedfmt:Y`) or without its trailing zeros, and nothing
  for a zero fraction (`fixedfmt:N`) — `algo::u64_FmtBufDec`'s output;
* `ReadStrptrMaybe(row, in)`: an optional sign, digits with at most one `.`,
  digits after the `nplace`-th fractional one ignored (but still digits), the
  missing ones taken as zeros; the field written only on success.

**`dmmeta.numstr`** (`cpp/amc/numstr.cpp`), base 10: an `rpascal` `Smallstr`
holds a number of type `numtype`.

* `Getnum(row)`, `GetnumOk(row)`: the value, and whether it is valid (`amc`'s
  `bool &ok`; CSubset returns one scalar and has no address of a local, as
  `span_parse_u64`/`_ok`). The empty string is `0`;
* `Geti64(row)`: the value as `i64`; `GetnumDflt(row, dflt)`: the value, or
  `dflt` when not valid;
* `SetnumMaybe(row, rhs)`: `rhs` in decimal (signed for `i64`) when it fits,
  `false` otherwise.

**`dmmeta.substr`** (`cpp/amc/substr.cpp`, `algo::Pathcomp`): a field with no
storage, the part of an `rpascal` source string that `expr` names. Each
step `cXY` searches for `c` from the left (`X = L`) or the right of the
current window and keeps the part on its left (`Y = L`) or right; a byte not
found counts as found at the far end. `Get2(s)` is the steps over any span
(`amc` emits it for `ssimdb` namespaces), `Get(row)` over the source field.
Both return the span (a window onto the source): reading it into the
field's type is the caller's (`span_parse_*`, `SetStrptr`).
-/

namespace Amcc.Gen.T5b

open CSubset Amcc.Gen

/-- `uint8_t` literal. -/
def u8l (n : Nat) : Expr := .lit (.u8 n.toUInt8)

/-- `row->f`. -/
def rowF (f : Ident) : LVal := fx "row" f

/-- The row parameter. -/
def rowP (o : Ident) : Ident × ValTy := ("row", ptrT o)

/-! ## `fdec` -/

/-- One `fdec` field. -/
structure Fd where
  owner : Ident
  fld : Ident
  /-- The field's type: `u32` or `u64` (an `i64` is `u64`, `signed`). -/
  t : ScalarTy
  signed : Bool
  np : Nat
  fixed : Bool
  deriving Repr, Inhabited, DecidableEq

variable (q : Fd)

def Fd.fn (op : String) : Ident := s!"{q.owner}_{q.fld}_{op}"

/-- `10^nplace`. -/
def Fd.S : Nat := 10 ^ q.np

/-- The largest magnitude the reader accepts. -/
def Fd.L : Nat := if q.signed then 2 ^ 63 - 1 else if q.t == .u32 then 2 ^ 32 - 1 else 2 ^ 64 - 1

/-- The field, widened to `u64`. -/
def Fd.val : Expr := if q.t == .u64 then .rd (rowF q.fld) else .cast .u64 (.rd (rowF q.fld))

/-- `T GetScale()`. -/
def getScaleDef : FunDef :=
  { name := q.fn "GetScale", params := [], ret := some (.scalar q.t), locals := [],
    body := ret (litOf q.t q.S) }

/-- `T GetInt(row)`: `f / S`; for `i64`, the magnitude's quotient, negated. -/
def getIntDef : FunDef :=
  { name := q.fn "GetInt", params := [rowP q.owner], ret := some (.scalar q.t), locals := [],
    body := ret (if q.signed then
        .cond (lt (.rd (rowF q.fld)) (u64l (2 ^ 63)))
          (.bin .div (.rd (rowF q.fld)) (u64l q.S))
          (sub (u64l 0) (.bin .div (sub (u64l 0) (.rd (rowF q.fld))) (u64l q.S)))
      else .bin .div (.rd (rowF q.fld)) (litOf q.t q.S)) }

/-- `(*out)[x] = e;` -/
def putAt (x : Ident) (e : Expr) : Stmt := .assign (.idx (.deref "out") (.var x)) e

def printLocals : List LocalDef :=
  [u64L "v", u64L "fr", u64L "p", u32L "k", u32L "r"] ++ (if q.fixed then [] else [u32L "j"])

/-- `Print`'s sign: `-`, and the magnitude, for a negative `i64`. -/
def printSign : List Stmt :=
  if q.signed then
    [when (le (u64l (2 ^ 63)) (rv "v"))
      [putAt "pos" (u8l 45), set (lv "pos") (add (rv "pos") (u32l 1)), set (lv "v") (sub (u64l 0) (rv "v"))]]
  else []

/-- `Print` from the magnitude `v` on. The fraction's digits are those of
`10^k + fr` (`ssim_put_u64`) with the leading `1` overwritten by the `.`. -/
def printRest : List Stmt :=
  [ set (lv "fr") (.bin .mod (rv "v") (u64l q.S))
  , callTo "r" "ssim_put_u64" [rv "out", rv "pos", .bin .div (rv "v") (u64l q.S)]
  , set (lv "p") (u64l q.S) ]
  ++ (if q.fixed then [] else
      [ when (eq (rv "fr") (u64l 0)) [ret (rv "r")]
      , .forN "j" (.lit q.np) (blk [when (eq (.bin .mod (rv "fr") (u64l 10)) (u64l 0))
          [set (lv "fr") (.bin .div (rv "fr") (u64l 10)), set (lv "p") (.bin .div (rv "p") (u64l 10))]]) ])
  ++ [ set (lv "k") (rv "r")
     , callTo "r" "ssim_put_u64" [rv "out", rv "r", add (rv "fr") (rv "p")]
     , putAt "k" (u8l 46), ret (rv "r") ]

/-- `uint32_t Print(row, out, pos)`. -/
def printDef : FunDef :=
  { name := q.fn "Print", params := [rowP q.owner, ("out", SsimLib.lineTy), ("pos", .scalar .u32)],
    ret := some (.scalar .u32), locals := printLocals q,
    body := blk ([set (lv "v") q.val] ++ printSign q ++ printRest q) }

def readLocals : List LocalDef :=
  [u32L "n", u32L "i", LocalDef.zeroed "c" .u8, u32L "st", boolL "neg", boolL "dot", u32L "nf",
   u64L "val", u64L "d", boolL "ok"]

/-- `val = val * 10 + d` when it stays `≤ L`; `ok = false` otherwise. -/
def addDigit (L : Nat) (d : Expr) : Stmt :=
  ifte (le (rv "val") (.bin .div (sub (u64l L) d) (u64l 10)))
    [set (lv "val") (add (.bin .mul (rv "val") (u64l 10)) d)]
    [set (lv "ok") (bl false)]

/-- One byte of the reader. -/
def readByte : List Stmt :=
  [ set (lv "c") (.spanAt (rv "in") (rv "i"))
  , ifte (eq (rv "c") (u8l 46))
      [set (lv "ok") (land (rv "ok") (lnot (rv "dot"))), set (lv "dot") (bl true)]
      [ifte (land (le (u8l 48) (rv "c")) (le (rv "c") (u8l 57)))
        [when (lt (rv "nf") (u32l q.np))
          [ set (lv "d") (sub (.cast .u64 (rv "c")) (u64l 48))
          , addDigit q.L (rv "d")
          , when (rv "dot") [set (lv "nf") (add (rv "nf") (u32l 1))] ]]
        [set (lv "ok") (bl false)]] ]

/-- The reader's scan: the sign, the bytes, the missing places. -/
def readScan : List Stmt :=
  [ set (lv "n") (.spanLen (rv "in"))
  , set (lv "ok") (bl true)
  , when (lt (u32l 0) (rv "n"))
      [ set (lv "c") (.spanAt (rv "in") (u32l 0))
      , when (lor (eq (rv "c") (u8l 43)) (eq (rv "c") (u8l 45)))
          [set (lv "neg") (eq (rv "c") (u8l 45)), set (lv "st") (u32l 1)] ]
  , .forN "i" (.var "n") (blk [when (le (rv "st") (rv "i")) (readByte q)])
  , .forN "i" (.lit q.np) (blk [when (le (rv "nf") (rv "i")) [addDigit q.L (u64l 0)]]) ]

/-- `bool ReadOk(in)`: whether `in` reads (internal). -/
def readOkDef : FunDef :=
  { name := q.fn "ReadOk", params := [("in", .span)], ret := some (.scalar .bool), locals := readLocals,
    body := blk (readScan q ++ [ret (land (rv "ok") (lor (bl q.signed) (lnot (rv "neg"))))]) }

/-- `T ReadVal(in)`: the value `in` reads, when it does (`0` for a `-` on an unsigned field; internal). -/
def readValDef : FunDef :=
  { name := q.fn "ReadVal", params := [("in", .span)], ret := some (.scalar q.t), locals := readLocals,
    body := blk (readScan q ++ [ret (if q.signed then .cond (rv "neg") (sub (u64l 0) (rv "val")) (rv "val")
      else .cond (rv "neg") (litOf q.t 0) (if q.t == .u64 then rv "val" else .cast q.t (rv "val")))]) }

/-- `bool ReadStrptrMaybe(row, in)`: the field written only when `in` reads. -/
def readDef : FunDef :=
  { name := q.fn "ReadStrptrMaybe", params := [rowP q.owner, ("in", .span)],
    ret := some (.scalar .bool), locals := [boolL "ok", LocalDef.zeroed "x" q.t],
    body := blk [ callTo "ok" (q.fn "ReadOk") [rv "in"]
                , when (rv "ok") [callTo "x" (q.fn "ReadVal") [rv "in"], set (rowF q.fld) (rv "x")]
                , ret (rv "ok") ] }

def Fd.funs : List FunDef := [getScaleDef q, getIntDef q, printDef q, readOkDef q, readValDef q, readDef q]

/-! ## `numstr` -/

/-- One `numstr` field: an `rpascal` string of capacity `N` holding a number
of type `t` (`u32`, `u64`; `i64` is `u64`, `signed`). -/
structure Ns where
  owner : Ident
  fld : Ident
  t : ScalarTy
  signed : Bool
  N : Nat
  deriving Repr, Inhabited, DecidableEq

variable (z : Ns)

def Ns.fn (op : String) : Ident := s!"{z.owner}_{z.fld}_{op}"

/-- The string as a span (`Getary`'s expression). -/
def Ns.span : Expr := Templates.Ssim.strSpan z.owner z.fld

/-- The parser `Getnum` calls, and the one `GetnumOk` calls. -/
def Ns.parseFn : Ident := if z.signed then "span_parse_i64" else "span_parse_u64"
def Ns.okFn : Ident := if z.signed then "span_parse_i64_ok" else "span_parse_u64_ok"

/-- `v`, in the number's type. -/
def Ns.ofV (e : Expr) : Expr := if z.t == .u64 then e else .cast z.t e

/-- `T Getnum(row)`: the parse (`0` when it fails, so `0` for the empty string). -/
def getnumDef : FunDef :=
  { name := z.fn "Getnum", params := [rowP z.owner], ret := some (.scalar z.t), locals := [u64L "v"],
    body := blk [callTo "v" z.parseFn [z.span], ret (z.ofV (rv "v"))] }

/-- `bool GetnumOk(row)`: empty, or a number of the type. -/
def getnumOkDef : FunDef :=
  { name := z.fn "GetnumOk", params := [rowP z.owner], ret := some (.scalar .bool),
    locals := [boolL "b"] ++ (if z.t == .u32 then [u64L "v"] else []),
    body := blk <|
      [ when (eq (.rd (rowF ("n_" ++ z.fld))) (u8l 0)) [ret (bl true)]
      , callTo "b" z.okFn [z.span] ]
      ++ (if z.t == .u32 then
          [ callTo "v" "span_parse_u64" [z.span]
          , ret (land (rv "b") (le (rv "v") (u64l (2 ^ 32 - 1)))) ]
        else [ret (rv "b")]) }

/-- `i64 Geti64(row)`: `Getnum`, widened. -/
def geti64Def : FunDef :=
  { name := z.fn "Geti64", params := [rowP z.owner], ret := some (.scalar .u64),
    locals := [LocalDef.zeroed "v" z.t],
    body := blk [callTo "v" (z.fn "Getnum") [rv "row"], ret (if z.t == .u64 then rv "v" else .cast .u64 (rv "v"))] }

/-- `T GetnumDflt(row, dflt)`. -/
def getnumDfltDef : FunDef :=
  { name := z.fn "GetnumDflt", params := [rowP z.owner, ("dflt", .scalar z.t)], ret := some (.scalar z.t),
    locals := [boolL "b", LocalDef.zeroed "v" z.t],
    body := blk [ callTo "b" (z.fn "GetnumOk") [rv "row"], callTo "v" (z.fn "Getnum") [rv "row"]
                , ret (.cond (rv "b") (rv "v") (rv "dflt")) ] }

/-- `bool SetnumMaybe(row, rhs)`: the digits right to left, then the sign
and the count; nothing written when they do not fit. -/
def setnumDef : FunDef :=
  { name := z.fn "SetnumMaybe", params := [rowP z.owner, ("rhs", .scalar .u64)], ret := some (.scalar .bool),
    locals := [u64L "v", boolL "neg", u64L "t", u32L "nd", u32L "len", u32L "j", u32L "k"],
    body := blk <|
      [set (lv "v") (rv "rhs")]
      ++ (if z.signed then
          [when (le (u64l (2 ^ 63)) (rv "v")) [set (lv "neg") (bl true), set (lv "v") (sub (u64l 0) (rv "v"))]]
        else [])
      ++ [ set (lv "t") (rv "v"), set (lv "nd") (u32l 1)
         , .forN "j" (.lit 19) (blk [ set (lv "t") (.bin .div (rv "t") (u64l 10))
                                    , when (ne (rv "t") (u64l 0)) [set (lv "nd") (add (rv "nd") (u32l 1))] ])
         , set (lv "len") (.cond (rv "neg") (add (rv "nd") (u32l 1)) (rv "nd"))
         , when (lt (u32l z.N) (rv "len")) [ret (bl false)]
         , set (lv "t") (rv "v")
         , .forN "j" (.var "nd") (blk
             [ set (lv "k") (sub (sub (rv "len") (u32l 1)) (rv "j"))
             , set (.idx (rowF z.fld) (.var "k")) (.cast .u8 (add (.bin .mod (rv "t") (u64l 10)) (u64l 48)))
             , set (lv "t") (.bin .div (rv "t") (u64l 10)) ])
         , when (rv "neg") [set (.idx (rowF z.fld) (.lit 0)) (u8l 45)]
         , set (rowF ("n_" ++ z.fld)) (.cast .u8 (rv "len"))
         , ret (bl true) ] }

def Ns.funs : List FunDef := [getnumDef z, getnumOkDef z, geti64Def z, getnumDfltDef z, setnumDef z]

/-! ## `substr` -/

/-- One `substr` field: its name, its source (an `rpascal` string of the
same ctype), and `Pathcomp`'s steps `(c, from the right, keep the right)`. -/
structure Sb where
  owner : Ident
  fld : Ident
  src : Ident
  steps : List (Nat × Bool × Bool)
  deriving Repr, Inhabited, DecidableEq

variable (b : Sb)

def Sb.fn (op : String) : Ident := s!"{b.owner}_{b.fld}_{op}"

/-- One step over the window `st … en` of `s`: `k` is the first (from the
left) or last (from the right) index of `c` in it, `fd` whether there is one.
Then the window keeps the left part (`en = k`) or the right one
(`st = k + 1`); not found, the search ends at the far end (`en` from the
left, `st` from the right), so the part kept is everything or nothing. -/
def stepS (s : Nat × Bool × Bool) : List Stmt :=
  let (c, fromR, toR) := s
  let far := if fromR then rv "st" else rv "en"
  [ set (lv "fd") (bl false)
  , .forN "i" (.var "n") (blk [when
      (land (land (le (rv "st") (rv "i")) (lt (rv "i") (rv "en")))
        (land (if fromR then bl true else lnot (rv "fd")) (eq (.spanAt (rv "s") (rv "i")) (u8l c))))
      [set (lv "k") (rv "i"), set (lv "fd") (bl true)]])
  , if toR then set (lv "st") (.cond (rv "fd") (add (rv "k") (u32l 1)) far)
    else set (lv "en") (.cond (rv "fd") (rv "k") far) ]

def pathLocals : List LocalDef := [u32L "n", u32L "st", u32L "en", u32L "i", u32L "k", boolL "fd"]

/-- `amcc_span Get2(amcc_span s)`: `Pathcomp(s, expr)`. -/
def get2Def : FunDef :=
  { name := b.fn "Get2", params := [("s", .span)], ret := some .span, locals := pathLocals,
    body := blk <|
      [set (lv "n") (.spanLen (rv "s")), set (lv "en") (rv "n")]
      ++ b.steps.flatMap stepS
      ++ [ret (.spanSub (rv "s") (rv "st") (sub (rv "en") (rv "st")))] }

/-- `amcc_span Get(row)`: `Get2` of the source. -/
def getDef : FunDef :=
  let sp : Expr := Templates.Ssim.strSpan b.owner b.src
  { name := b.fn "Get", params := [rowP b.owner], ret := some .span,
    locals := [{ name := "r", ty := .span, init := sp }],
    body := blk [callTo "r" (b.fn "Get2") [sp], ret (rv "r")] }

def Sb.funs : List FunDef := [get2Def b, getDef b]

end Amcc.Gen.T5b

namespace Amcc.Gen.T5b

open Dmmeta

/-! ## From the schema -/

/-- Every `fdec` field, in record order (the checker has made each an
integer field of a known width). -/
def fdecs (d : Db) : List Fd :=
  d.attrs.filterMap fun a => match a.data with
    | .fdec np fx => do
      let f ← d.field? a.ctype a.field
      let t ← scalarField d a.ctype a.field
      pure { owner := mangle a.ctype, fld := mangle a.field, t, signed := f.arg == "i64", np, fixed := fx }
    | _ => none

/-- Every `numstr` field, in record order. -/
def numstrs (d : Db) : List Ns :=
  d.attrs.filterMap fun a => match a.data with
    | .numstr nt _ _ => do
      let (n, _, _, _) ← d.smallstr? a.ctype a.field
      let t : CSubset.ScalarTy := if nt == "u32" then .u32 else .u64
      pure { owner := mangle a.ctype, fld := mangle a.field, t, signed := nt == "i64", N := n }
    | _ => none

/-- Every `substr` field, in record order. -/
def substrs (d : Db) : List Sb :=
  d.attrs.filterMap fun a => match a.data with
    | .substr e _ x => (substrSteps e).map fun st =>
      { owner := mangle a.ctype, fld := mangle a.field, src := mangle x, steps := st }
    | _ => none

/-- The card's functions, field by field. -/
def funs (d : Db) : List CSubset.FunDef :=
  (fdecs d).flatMap Fd.funs ++ (numstrs d).flatMap Ns.funs ++ (substrs d).flatMap Sb.funs

end Amcc.Gen.T5b
