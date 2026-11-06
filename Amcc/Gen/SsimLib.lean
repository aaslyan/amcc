import Amcc.Gen.SpanLib

/-!
# The ssim line library (card `ssim-read`)

Fixed CSubset functions the generated ssim readers and printers call, written
once and printed into any program using them (`withLib`, after
`SpanLib.withLib`'s rule):

- three scans over a read-only span, one loop shape (`span_find_byte`'s) with
  a byte predicate: `ssim_skip_ws` (the first byte that is not whitespace),
  `ssim_find_ws` (the first whitespace byte), `ssim_find_unsafe` (the first
  byte `amc` would quote);
- three writers into the caller's line, `uint8_t (*out)[1024]`, each from
  position `pos`, returning the position after what it wrote:
  `ssim_put_u64` (decimal, no leading zeros), `ssim_put_i64` (a `-`, then the
  magnitude), `ssim_put_str` (the bytes, or `""` when empty).

Here: the functions and their pure models on `List UInt8`/`Nat`, and the
facts about the models the round trip needs. The call specifications are in
`Gen/SsimLibProof.lean`.
-/

namespace Amcc.Gen.SsimLib

open CSubset

private def rv (x : Ident) : Expr := .rd (.var x)
private def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e
private def u8l (n : Nat) : Expr := .lit (.u8 (UInt8.ofNat n))
private def u32l (n : Nat) : Expr := .lit (.u32 (UInt32.ofNat n))
private def eqc (e : Expr) (n : Nat) : Expr := .bin .eq e (u8l n)
private def inRange (e : Expr) (lo hi : Nat) : Expr :=
  .bin .land (.bin .le (u8l lo) e) (.bin .le e (u8l hi))

/-- The line every printer writes into: `uint8_t (*out)[1024]`. -/
def lineLen : Nat := 1024

def lineTy : ValTy := .ptr (.arr (.scalar .u8) lineLen)

/-! ## The byte classes -/

/-- Whitespace: space, tab, LF, CR. -/
def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

/-- `amc`'s quote-safe bytes (`algo_lib::_db.SsimQuotesafe`):
`a-z A-Z 0-9` and `_ ; & * ^ % $ @ . ! : , + / -`. A value of these alone is printed unquoted. -/
def isSafe (c : UInt8) : Bool :=
  (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || (48 ≤ c && c ≤ 57) ||
  c == 95 || c == 59 || c == 38 || c == 42 || c == 94 || c == 37 || c == 36 ||
  c == 64 || c == 46 || c == 33 || c == 58 || c == 44 || c == 43 || c == 47 || c == 45

/-- `isWs` on the local `c`. -/
def wsExpr : Expr :=
  .bin .lor (eqc (rv "c") 32) (.bin .lor (eqc (rv "c") 9)
    (.bin .lor (eqc (rv "c") 10) (eqc (rv "c") 13)))

/-- `isSafe` on the local `c`. -/
def safeExpr : Expr :=
  [inRange (rv "c") 97 122, inRange (rv "c") 65 90, inRange (rv "c") 48 57,
   eqc (rv "c") 95, eqc (rv "c") 59, eqc (rv "c") 38, eqc (rv "c") 42, eqc (rv "c") 94,
   eqc (rv "c") 37, eqc (rv "c") 36, eqc (rv "c") 64, eqc (rv "c") 46, eqc (rv "c") 33,
   eqc (rv "c") 58, eqc (rv "c") 44, eqc (rv "c") 43, eqc (rv "c") 47].foldr
    (fun a b => .bin .lor a b) (eqc (rv "c") 45)

/-! ## The scans -/

/-- The scan with predicate `pe` on the byte `c`: `r` stays `n` until the
first byte satisfying it. -/
def findPBody (pe : Expr) : List Stmt := [
  setv "n" (.spanLen (rv "s")),
  setv "r" (rv "n"),
  .forN "i" (.var "n") (Stmt.block [
    .cond (.bin .eq (rv "r") (rv "n"))
      (Stmt.block [setv "c" (.spanAt (rv "s") (rv "i")),
        .cond pe (setv "r" (rv "i")) .skip]) .skip]),
  .ret (some (rv "r"))]

def findPDef (name : Ident) (pe : Expr) : FunDef :=
  { name, params := [("s", .span)], ret := some (.scalar .u32),
    locals := [LocalDef.zeroed "r" .u32, LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32,
               LocalDef.zeroed "c" .u8],
    body := Stmt.block (findPBody pe) }

/-- `uint32_t ssim_skip_ws(amcc_span s)`: the first byte that is not
whitespace, or the length. -/
def skipWsDef : FunDef := findPDef "ssim_skip_ws" (.un .lnot wsExpr)

/-- `uint32_t ssim_find_ws(amcc_span s)`: the first whitespace byte, or the
length. -/
def findWsDef : FunDef := findPDef "ssim_find_ws" wsExpr

/-- `uint32_t ssim_find_unsafe(amcc_span s)`: the first byte `amc` would
quote, or the length. -/
def findUnsafeDef : FunDef := findPDef "ssim_find_unsafe" (.un .lnot safeExpr)

/-! ## The writers -/

/-- `(*out)[x] = e;` -/
def putAt (x : Ident) (e : Expr) : Stmt := .assign (.idx (.deref "out") (.var x)) e

/-- `(*out)[pos] = e; pos = pos + 1;` -/
def put1 (e : Expr) : List Stmt :=
  [putAt "pos" e, setv "pos" (.bin .add (rv "pos") (u32l 1))]

/-- `10^19`, the largest power of ten below `2^64`. -/
def p19 : UInt64 := 10000000000000000000

/-- One digit of `ssim_put_u64`: the digit of `v` at the power `p`, written
once a nonzero digit has been (or at `p = 1`). -/
def digitStep : List Stmt := [
  setv "d" (.bin .mod (.bin .div (rv "v") (rv "p")) (.lit (.u64 10))),
  .cond (.bin .lor (rv "st") (.bin .lor (.bin .ne (rv "d") (.lit (.u64 0)))
      (.bin .eq (rv "p") (.lit (.u64 1)))))
    (Stmt.block (put1 (.cast .u8 (.bin .add (rv "d") (.lit (.u64 48)))) ++
      [setv "st" (.lit (.bool true))])) .skip,
  setv "p" (.bin .div (rv "p") (.lit (.u64 10)))]

/-- `uint32_t ssim_put_u64(uint8_t (*out)[1024], uint32_t pos, uint64_t v)`:
`v` in decimal at `pos`, no leading zeros (`0` is `"0"`). -/
def putU64Def : FunDef :=
  { name := "ssim_put_u64", params := [("out", lineTy), ("pos", .scalar .u32), ("v", .scalar .u64)],
    ret := some (.scalar .u32),
    locals := [{ name := "p", ty := .scalar .u64, init := .lit (.u64 p19) },
               LocalDef.zeroed "d" .u64, LocalDef.zeroed "j" .u32, LocalDef.zeroed "st" .bool],
    body := Stmt.block [.forN "j" (.lit 20) (Stmt.block digitStep), .ret (some (rv "pos"))] }

/-- `uint32_t ssim_put_i64(uint8_t (*out)[1024], uint32_t pos, uint64_t v)`:
the two's complement `v` in signed decimal: `-` and the magnitude when
negative. -/
def putI64Def : FunDef :=
  { name := "ssim_put_i64", params := [("out", lineTy), ("pos", .scalar .u32), ("v", .scalar .u64)],
    ret := some (.scalar .u32), locals := [LocalDef.zeroed "r" .u32],
    body := Stmt.block [
      .cond (.bin .le (.lit (.u64 9223372036854775808)) (rv "v"))
        (Stmt.block (put1 (u8l 45) ++ [setv "v" (.bin .sub (.lit (.u64 0)) (rv "v"))])) .skip,
      .call (some "r") "ssim_put_u64" [rv "out", rv "pos", rv "v"],
      .ret (some (rv "r"))] }

/-- `uint32_t ssim_put_str(uint8_t (*out)[1024], uint32_t pos, amcc_span s)`:
the bytes of `s` at `pos`, or `""` when `s` is empty (`amc` quotes an empty
value). -/
def putStrDef : FunDef :=
  { name := "ssim_put_str", params := [("out", lineTy), ("pos", .scalar .u32), ("s", .span)],
    ret := some (.scalar .u32),
    locals := [LocalDef.zeroed "n" .u32, LocalDef.zeroed "i" .u32, LocalDef.zeroed "k" .u32],
    body := Stmt.block [
      setv "n" (.spanLen (rv "s")),
      .cond (.bin .eq (rv "n") (u32l 0))
        (Stmt.block (put1 (u8l 34) ++ put1 (u8l 34) ++ [.ret (some (rv "pos"))])) .skip,
      .forN "i" (.var "n") (Stmt.block [
        setv "k" (.bin .add (rv "pos") (rv "i")),
        putAt "k" (.spanAt (rv "s") (rv "i"))]),
      .ret (some (.bin .add (rv "pos") (rv "n")))] }

/-- The library, callees first. -/
def defs : List FunDef :=
  [skipWsDef, findWsDef, findUnsafeDef, putU64Def, putI64Def, putStrDef]

/-- **`p` with the span and ssim library functions it does not define**,
first (the span functions before the ssim ones that use them). -/
def withLib (p : Program) : Program :=
  let absent (n : Ident) := !(p.funs.any (·.name == n))
  -- The readers' and printers' statements (`SsimProof.Lib`, `SsimPrint.Printers`)
  -- cite the whole library, so all of it goes in, whichever field kinds the
  -- schema has (`span_eq` only when called).
  let span := SpanLib.defs.filter (fun d => d.name != "span_eq" && absent d.name)
  let p' := { p with funs := span ++ defs.filter (fun d => absent d.name) ++ p.funs }
  SpanLib.withLib p'

/-- checked by: `lake build` -/
example : Wf.check { structs := [], globals := [], funs := defs } = [] := rfl

/-! ## The models -/

/-- The first index whose byte satisfies `P`, or the length. -/
def findP (P : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | c :: w => if P c then 0 else findP P w + 1

/-- The decimal digits of `n` without leading zeros (`[]` for `0`). -/
def decNZ (n : Nat) : List UInt8 :=
  if n = 0 then [] else decNZ (n / 10) ++ [UInt8.ofNat (n % 10 + 48)]
decreasing_by omega

/-- `n` in decimal: `"0"` for zero. -/
def decStr (n : Nat) : List UInt8 := if n = 0 then [48] else decNZ n

/-- A two's complement word in signed decimal. -/
def i64Str (v : UInt64) : List UInt8 :=
  if v.toNat < 2 ^ 63 then decStr v.toNat else 45 :: decStr (2 ^ 64 - v.toNat)

/-- How `ssim_put_str` prints a string. -/
def strOut (w : List UInt8) : List UInt8 := if w = [] then [34, 34] else w

/-- `bs` with `w` written from `pos`. -/
def wr (bs : List UInt8) (pos : Nat) (w : List UInt8) : List UInt8 :=
  bs.take pos ++ w ++ bs.drop (pos + w.length)

#guard decStr 0 = [48]
#guard decStr 120 = [49, 50, 48]
#guard i64Str (0 - 5) = [45, 53]
#guard i64Str 9223372036854775808 = 45 :: decStr 9223372036854775808
#guard findP isWs [97, 32, 98] = 1
#guard findP (fun c => !isSafe c) [97, 98] = 2

end Amcc.Gen.SsimLib
