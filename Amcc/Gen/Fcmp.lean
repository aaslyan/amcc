import Amcc.Gen.Basic

/-!
# Comparing a string field (card `t6b`, row group `fcmp`)

`dmmeta.fcmp field:<ctype>.<field> versionsort:N casesens:<Y|N>` on a
`Smallstr` field gives it `Cmp` and `Lt` (`cpp/amc/cmp.cpp`,
`tfunc_Cmp_Cmp`, `tfunc_Cmp_Lt`, `tfunc_Cmp_Nextchar`). `amc` walks both
strings with `Nextchar`, which downcases a letter when `casesens:N`: the
first character that differs decides, and when one string is a prefix of the
other, the shorter is less.

AMCC compares two spans with one library function, proved once:

* `uint8_t span_cmp(amcc_span a, amcc_span b, bool ci)`: `0` when `a` is
  below `b`, `1` when equal, `2` when above (`amc`'s `-1`/`0`/`1` plus one,
  as `Ccmp.Cmp`); with `ci`, `A`…`Z` compare as `a`…`z`. One `forN` over
  the shorter length, then the lengths.

and, for the field `f` of `C`,

* `uint8_t C_f_Cmp(C *lhs, C *rhs)`: `span_cmp` of the two rows' strings;
* `bool C_f_Lt(C *lhs, C *rhs)`: whether that is `0`.

`Nextchar` is the case fold inside `span_cmp`'s loop: `amc` emits it as a
private helper with an in-out index, which CSubset cannot pass (no address
of a local). `versionsort:Y` (digits read as one number) is rejected.
-/

namespace Amcc.Gen.Fcmp

open CSubset Amcc.Gen

def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e
def u8l (n : Nat) : Expr := .lit (.u8 (UInt8.ofNat n))

/-- `if (ci && 64 < x && x < 91) x = x + 32;` -/
def foldS (x : Ident) : Stmt :=
  .cond (land (rv "ci") (land (lt (u8l 64) (rv x)) (lt (rv x) (u8l 91))))
    (setv x (add (rv x) (u8l 32))) .skip

/-- One position of the loop, while no byte has differed. -/
def stepSS : List Stmt :=
  [ setv "x" (.spanAt (rv "a") (rv "i")), setv "y" (.spanAt (rv "b") (rv "i"))
  , foldS "x", foldS "y"
  , .cond (lt (rv "x") (rv "y")) (setv "r" (u8l 0))
      (.cond (lt (rv "y") (rv "x")) (setv "r" (u8l 2)) .skip) ]

/-- `span_cmp`'s body. -/
def cmpBody : List Stmt :=
  [ setv "na" (.spanLen (rv "a")), setv "nb" (.spanLen (rv "b"))
  , setv "n" (rv "na")
  , .cond (lt (rv "nb") (rv "na")) (setv "n" (rv "nb")) .skip
  , .forN "i" (.var "n") (blk [.cond (eq (rv "r") (u8l 1)) (blk stepSS) .skip])
  , .cond (eq (rv "r") (u8l 1))
      (.cond (lt (rv "na") (rv "nb")) (setv "r" (u8l 0))
        (.cond (lt (rv "nb") (rv "na")) (setv "r" (u8l 2)) .skip)) .skip
  , ret (rv "r") ]

/-- `uint8_t span_cmp(amcc_span a, amcc_span b, bool ci)` -/
def cmpDef : FunDef :=
  { name := "span_cmp", params := [("a", .span), ("b", .span), ("ci", .scalar .bool)]
  , ret := some (.scalar .u8)
  , locals := [u32L "na", u32L "nb", u32L "n", u32L "i",
               { name := "r", ty := .scalar .u8, init := u8l 1 },
               LocalDef.zeroed "x" .u8, LocalDef.zeroed "y" .u8]
  , body := blk cmpBody }

/-- One field with a `dmmeta.fcmp`: the owner's and the field's C names,
and whether the comparison folds case. -/
structure Fc where
  owner : Ident
  fld : Ident
  ci : Bool
  deriving Repr, Inhabited, DecidableEq

variable (f : Fc)

/-- `<Owner>_<field>_<op>` -/
def Fc.fn (op : String) : Ident := s!"{f.owner}_{f.fld}_{op}"

/-- `x->f` as a span: its array from 0, its count. -/
def strOf (x fld : Ident) : Expr :=
  .spanOf (fx x fld) (u32l 0) (.cast .u32 (rf x ("n_" ++ fld)))

/-- `_r = span_cmp(lhs's string, rhs's string, ci);` -/
def callS : Stmt :=
  callTo "_r" "span_cmp" [strOf "lhs" f.fld, strOf "rhs" f.fld, bl f.ci]

def fieldDef (op : String) (r : ScalarTy) (e : Expr) : FunDef :=
  { name := f.fn op, params := [("lhs", ptrT f.owner), ("rhs", ptrT f.owner)], ret := some (.scalar r)
  , locals := [LocalDef.zeroed "_r" .u8], body := blk [callS f, ret e] }

/-- `uint8_t C_f_Cmp(C *lhs, C *rhs)` -/
def fcmpDef : FunDef := fieldDef f "Cmp" .u8 (rv "_r")

/-- `bool C_f_Lt(C *lhs, C *rhs)` -/
def fltDef : FunDef := fieldDef f "Lt" .bool (eq (rv "_r") (u8l 0))

def defs : List FunDef := [fcmpDef f, fltDef f]

/-! ## The model -/

/-- `Nextchar`'s case fold: with `ci`, `A`…`Z` as `a`…`z`. -/
def foldB (ci : Bool) (c : UInt8) : UInt8 :=
  if ci && decide (64 < c) && decide (c < 91) then c + 32 else c

/-- The three-way comparison of two byte strings: the first byte that
differs decides; a proper prefix is below. -/
def cmpW : List UInt8 → List UInt8 → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | x :: xs, y :: ys => if x < y then 0 else if y < x then 2 else cmpW xs ys

/-- What `span_cmp a b ci` computes. -/
def cmpF (ci : Bool) (a b : List UInt8) : Nat := cmpW (a.map (foldB ci)) (b.map (foldB ci))

#guard cmpF false [97, 98] [97, 99] = 0
#guard cmpF false [97] [97, 99] = 0
#guard cmpF false [66] [97] = 0
#guard cmpF true [66] [97] = 2
#guard cmpF true [65, 66] [97, 98] = 1

end Amcc.Gen.Fcmp
