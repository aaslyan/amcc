import Amcc.Gen.Basic

/-!
# `Bitset` over one word, and `Pmask` (card `tier5-triage`)

A `dmmeta.fbitset` record on an integer `Val` field (`cpp/amc/bitset.cpp`)
gives it `amc`'s bit-set functions: the field is one word of `W` bits
(`u8`, `u32`, `u64`), `N` is `1`, and bit `i` is bit `i % W` of the word
(`amc`'s `elem_idx = i >> log2 W` picks the word, which a single word
ignores; the checked forms test `elem_idx < N`, i.e. `i < W`).

CSubset has `>>` but no `<<`: `1 << s` is written `2^(W-1) >> (W-1-s)`,
a shift count below `W` because `s` is masked to `W-1`, and `~x` is
`(2^W - 1) ^ x`. `(T)val << s` for a `bool` is `(T)val * (1 << s)`.

A `dmmeta.pmaskfld` record on such a field (`cpp/amc/pmask.cpp`) makes it a
presence mask: the other fields of the ctype, in declaration order, are its
members, member `k` owning bit `k`; each member gets `PresentQ`,
`SetPresent` and `Present_GetBit` (for a mask not named `pmask`, `Present`
is the mask's name in camel case, as `amc` does). The mask is a bit set
too, as `amc` makes it one.
-/

namespace Amcc.Gen.Bitset

open CSubset Amcc.Gen

/-- One single-word bit set: the field and its word type. -/
structure Bs where
  c : FieldCtx
  t : ScalarTy
  deriving Repr, Inhabited, DecidableEq

variable (b : Bs)

/-- The word's width. -/
def Bs.w : Nat := Dmmeta.bitfldBits b.t

/-- A literal of the word's type. -/
def Bs.lit (n : Nat) : Expr := litOf b.t n

/-- The word on the owner: `parent->f`. -/
def wL (f : Ident) : LVal := fx "parent" f

/-- The shift `(T)(i & (W-1))`. -/
def shE (i : Expr) : Expr := .cast b.t (.bin .band i (u32l (b.w - 1)))

/-- `(T)1 << s`, as `2^(W-1) >> ((W-1) - s)`. -/
def bitE (i : Expr) : Expr := .bin .shr (b.lit (2 ^ (b.w - 1))) (.bin .sub (b.lit (b.w - 1)) (shE b i))

/-- `~((T)1 << s)`. -/
def nbitE (i : Expr) : Expr := .bin .bxor (b.lit (2 ^ b.w - 1)) (bitE b i)

/-- `(bool)((w >> s) & 1)`. -/
def getE (f : Ident) (i : Expr) : Expr := .cast .bool (.bin .band (.bin .shr (.rd (wL f)) (shE b i)) (b.lit 1))

/-- `w | (1 << s)`. -/
def setE (f : Ident) (i : Expr) : Expr := .bin .bor (.rd (wL f)) (bitE b i)

/-- `w & ~(1 << s)`. -/
def clrE (f : Ident) (i : Expr) : Expr := .bin .band (.rd (wL f)) (nbitE b i)

/-- `(w & ~(1 << s)) | ((T)v << s)`. -/
def valE (f : Ident) (i v : Expr) : Expr := .bin .bor (clrE b f i) (.bin .mul (.cast b.t v) (bitE b i))

/-- `w | ((T)v << s)`. -/
def orvE (f : Ident) (i v : Expr) : Expr := .bin .bor (.rd (wL f)) (.bin .mul (.cast b.t v) (bitE b i))

def idx : Expr := rv "bit_idx"
def idxP : List (Ident × ValTy) := [("bit_idx", .scalar .u32)]
def valP : List (Ident × ValTy) := [("bit_idx", .scalar .u32), ("val", .scalar .bool)]

/-- `u32 N()`: `1`. Takes no parent (as a fixed `Inlary`'s `N`): it reads none. -/
def nDef : FunDef := b.c.fnR "N" [] (some (.scalar .u32)) [] [ret (u32l 1)]
/-- `u32 Nbits()`: `W` (`amc`'s `N() * W`); no parent either. -/
def nbitsDef : FunDef := b.c.fnR "Nbits" [] (some (.scalar .u32)) [] [ret (u32l b.w)]
/-- `bool qGetBit(u32 bit_idx)`: bit `bit_idx % W`. -/
def qGetBitDef : FunDef := b.c.fnP "qGetBit" idxP (some (.scalar .bool)) [] [ret (getE b b.c.fld idx)]
/-- `bool GetBit(u32 bit_idx)`: `false` past the word. -/
def getBitDef : FunDef :=
  b.c.fnP "GetBit" idxP (some (.scalar .bool)) [] [ret (land (lt idx (u32l b.w)) (getE b b.c.fld idx))]
def qSetBitDef : FunDef := b.c.fnP "qSetBit" idxP none [] [set (wL b.c.fld) (setE b b.c.fld idx)]
/-- Past the word: nothing. -/
def setBitDef : FunDef :=
  b.c.fnP "SetBit" idxP none [] [when (lt idx (u32l b.w)) [set (wL b.c.fld) (setE b b.c.fld idx)]]
def qClearBitDef : FunDef := b.c.fnP "qClearBit" idxP none [] [set (wL b.c.fld) (clrE b b.c.fld idx)]
def clearBitDef : FunDef :=
  b.c.fnP "ClearBit" idxP none [] [when (lt idx (u32l b.w)) [set (wL b.c.fld) (clrE b b.c.fld idx)]]
def qSetBitValDef : FunDef :=
  b.c.fnP "qSetBitVal" valP none [] [set (wL b.c.fld) (valE b b.c.fld idx (rv "val"))]
def qOrBitValDef : FunDef :=
  b.c.fnP "qOrBitVal" valP none [] [set (wL b.c.fld) (orvE b b.c.fld idx (rv "val"))]
/-- `bool BitsEmptyQ()`: the word is zero. -/
def bitsEmptyQDef : FunDef :=
  b.c.fnP "BitsEmptyQ" [] (some (.scalar .bool)) [] [ret (eq (.rd (wL b.c.fld)) (b.lit 0))]
def clearBitsAllDef : FunDef := b.c.fnP "ClearBitsAll" [] none [] [set (wL b.c.fld) (b.lit 0)]
/-- `void OrBits(O *rhs)`: `w |= rhs->w` (not under the root: `amc` skips it there). -/
def orBitsDef : FunDef :=
  b.c.fnP "OrBits" [("rhs", ptrT b.c.owner)] none []
    [set (wL b.c.fld) (.bin .bor (.rd (wL b.c.fld)) (rf "rhs" b.c.fld))]
/-- `void ClearBits(O *rhs)`: `w &= ~rhs->w`. -/
def clearBitsDef : FunDef :=
  b.c.fnP "ClearBits" [("rhs", ptrT b.c.owner)] none []
    [set (wL b.c.fld) (.bin .band (.rd (wL b.c.fld)) (.bin .bxor (b.lit (2 ^ b.w - 1)) (rf "rhs" b.c.fld)))]

/-- The bit `_i` of the word, as a word: `(w >> (T)_i) & 1`. -/
def bitAt (f : Ident) : Expr := .bin .band (.bin .shr (.rd (wL f)) (.cast b.t (rv "_i"))) (b.lit 1)

/-- `u64 Sum1s()`: the number of bits set, one bit per iteration. -/
def sum1sDef : FunDef :=
  b.c.fnP "Sum1s" [] (some (.scalar .u64)) [u64L "_sum", u32L "_i"]
    [ .forN "_i" (.lit b.w) (set (lv "_sum") (add (rv "_sum") (.cast .u64 (bitAt b b.c.fld))))
    , ret (rv "_sum") ]

/-- `u32 Sup()`: one past the highest bit set, `0` for an empty word. -/
def supDef : FunDef :=
  b.c.fnP "Sup" [] (some (.scalar .u32)) [u32L "_r", u32L "_i"]
    [ .forN "_i" (.lit b.w) (when (ne (bitAt b b.c.fld) (b.lit 0)) [set (lv "_r") (add (rv "_i") (u32l 1))])
    , ret (rv "_r") ]

/-- The functions; `OrBits`/`ClearBits` only off the root. -/
def funs : List FunDef :=
  [ nDef b, nbitsDef b, qGetBitDef b, getBitDef b, qSetBitDef b, setBitDef b, qClearBitDef b
  , clearBitDef b, qSetBitValDef b, qOrBitValDef b, bitsEmptyQDef b, clearBitsAllDef b ]
  ++ (if b.c.glob.isNone then [orBitsDef b, clearBitsDef b] else [])
  ++ [sum1sDef b, supDef b]

end Amcc.Gen.Bitset

namespace Amcc.Gen.Pmask

open CSubset Amcc.Gen Bitset

/-- One member of a presence mask: the mask (a `Bs`), the member's C name,
its bit, and `amc`'s `$Present` (`Present`, or the mask's name in camel case). -/
structure Pm where
  b : Bs
  m : Ident
  bit : Nat
  nm : String
  deriving Repr, Inhabited, DecidableEq

variable (q : Pm)

/-- The member's context: the mask's owner, the member's name. -/
def Pm.c : FieldCtx := { q.b.c with fld := q.m }

/-- `bool PresentQ()`: the member's bit of the mask. -/
def presentQDef : FunDef :=
  q.c.fnP (q.nm ++ "Q") [] (some (.scalar .bool)) [] [ret (getE q.b q.b.c.fld (u32l q.bit))]
/-- `void SetPresent()`: sets it. -/
def setPresentDef : FunDef :=
  q.c.fnP ("Set" ++ q.nm) [] none [] [set (wL q.b.c.fld) (setE q.b q.b.c.fld (u32l q.bit))]
/-- `u32 Present_GetBit()`: the bit's number; no parent. -/
def getBitDef : FunDef := q.c.fnR (q.nm ++ "_GetBit") [] (some (.scalar .u32)) [] [ret (u32l q.bit)]

def funs : List FunDef := [presentQDef q, setPresentDef q, getBitDef q]

end Amcc.Gen.Pmask

namespace Amcc.Gen.Bitset

/-- A bit set's functions, then its members' if it is a presence mask. -/
def emit (b : Bs) (ms : List Pmask.Pm) : Emit where
  funs := funs b ++ ms.flatMap Pmask.funs

end Amcc.Gen.Bitset
