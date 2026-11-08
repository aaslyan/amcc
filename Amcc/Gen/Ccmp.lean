import Amcc.Gen.Basic

/-!
# A ctype's comparison and hash (card `t5c`)

A `dmmeta.ccmp` record on a ctype (`cpp/amc/ctype.cpp`, `tfunc_Ctype_Cmp`,
`Eq`, `Lt`, `Update`, `Min`, `Max`, `UpdateMin`, `UpdateMax`) gives it a
comparison **lexicographic over its fields**, in declaration order; a
`dmmeta.chash` record (`tfunc_Ctype_Hash`) gives it a hash over the same
fields. AMCC generates them for a ctype whose fields are all scalar `Val`s
(`u8`, `u32`, `u64`, `bool`), each compared as a number (a `bool` is `0` or
`1`), through a cast to `u64`.

* `u8 Cmp(lhs, rhs)`: `0` when `lhs < rhs`, `1` when equal, `2` when
  greater — `amc`'s `i32` `-1`/`0`/`1` plus one (CSubset has no signed
  type). One conditional expression: the first field that differs decides.
* `bool Eq(lhs, rhs)`: every field equal. `bool Lt(lhs, rhs)` (`order:Y`):
  the strict lexicographic order, as one expression (`amc` calls `Cmp`).
* `bool Update(lhs, rhs)` (`order:Y`): when not `Eq`, every field of `rhs`
  copied into `lhs`; whether it copied.
* `C *Min(lhs, rhs)`, `C *Max(lhs, rhs)` (`minmax:Y`): `amc` returns the
  lesser (greater) *value*; a C subset function returns a scalar or a
  pointer, so these return a pointer to it — `lhs` when `lhs < rhs`
  (`rhs < lhs`), else `rhs` (`lhs`), as `amc` chooses.
  `UpdateMin`/`UpdateMax`: `rhs` copied into `lhs` when it is smaller
  (larger); whether it was.
* `u32 Hash(u32 prev, rhs)`: each field mixed in turn,
  `h = (u32)((((u64)h ^ (u64)x) * 0x9E3779B97F4A7C15) >> 32)` — the
  `Thash` hash's multiplier, where `amc` chains CRC32C (`_mm_crc32_u64`,
  which the subset cannot express).

Every function takes the rows by pointer (`amc`: by value or by reference).
-/

namespace Amcc.Gen.Ccmp

open CSubset Amcc.Gen

/-- One ctype with a `ccmp` record: its C name, its fields (C name and
type), and which of the optional functions it gets. -/
structure Cc where
  name : Ident
  fs : List (Ident × ScalarTy)
  order : Bool := false
  minmax : Bool := false
  hash : Bool := false
  deriving Repr, Inhabited, DecidableEq

variable (cc : Cc)

/-- `<C>_<op>`. -/
def Cc.fn (op : String) : Ident := s!"{cc.name}_{op}"

/-- `(u64)x->f`. -/
def fv (x f : Ident) : Expr := .cast .u64 (rf x f)

/-- **The three-way comparison**, as one expression: `0`, `1` or `2`. -/
def cmpE (a b : Ident) : List (Ident × ScalarTy) → Expr
  | [] => .lit (.u8 1)
  | (f, _) :: fs => .cond (lt (fv a f) (fv b f)) (.lit (.u8 0))
      (.cond (lt (fv b f) (fv a f)) (.lit (.u8 2)) (cmpE a b fs))

/-- Every field equal. -/
def eqE (a b : Ident) : List (Ident × ScalarTy) → Expr
  | [] => bl true
  | (f, _) :: fs => land (eq (fv a f) (fv b f)) (eqE a b fs)

/-- The strict lexicographic order. -/
def ltE (a b : Ident) : List (Ident × ScalarTy) → Expr
  | [] => bl false
  | (f, _) :: fs => lor (lt (fv a f) (fv b f)) (land (eq (fv a f) (fv b f)) (ltE a b fs))

/-- One field mixed into the hash: `(u32)((((u64)h ^ v) * K) >> 32)`. -/
def mixE (h v : Expr) : Expr :=
  .cast .u32 (.bin .shr (.bin .mul (.bin .bxor (.cast .u64 h) v) (u64l 0x9E3779B97F4A7C15)) (u64l 32))

/-- `lhs->f = rhs->f` for every field. -/
def copySS : List (Ident × ScalarTy) → List Stmt
  | [] => []
  | (f, _) :: fs => set (fx "lhs" f) (rf "rhs" f) :: copySS fs

/-- `_h = mix(_h, (u64)rhs->f)` for every field. -/
def hashSS : List (Ident × ScalarTy) → List Stmt
  | [] => []
  | (f, _) :: fs => set (lv "_h") (mixE (rv "_h") (fv "rhs" f)) :: hashSS fs

def Cc.ps : List (Ident × ValTy) := [("lhs", ptrT cc.name), ("rhs", ptrT cc.name)]

/-- A function of the two rows. -/
def Cc.fn2 (op : String) (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) : FunDef :=
  { name := cc.fn op, params := cc.ps, ret := r, locals := ls, body := blk body }

def cmpDef : FunDef := cc.fn2 "Cmp" (some (.scalar .u8)) [] [ret (cmpE "lhs" "rhs" cc.fs)]
def eqDef : FunDef := cc.fn2 "Eq" (some (.scalar .bool)) [] [ret (eqE "lhs" "rhs" cc.fs)]
def ltDef : FunDef := cc.fn2 "Lt" (some (.scalar .bool)) [] [ret (ltE "lhs" "rhs" cc.fs)]

/-- Copy `rhs` into `lhs` when `c` holds; return whether it did. -/
def updBody (c : Expr) : List Stmt :=
  [set (lv "_r") c, when (rv "_r") (copySS cc.fs), ret (rv "_r")]

def updateDef : FunDef :=
  cc.fn2 "Update" (some (.scalar .bool)) [boolL "_r"] (updBody cc (lnot (eqE "lhs" "rhs" cc.fs)))
def minDef : FunDef :=
  cc.fn2 "Min" (some (ptrT cc.name)) [] [ret (.cond (ltE "lhs" "rhs" cc.fs) (rv "lhs") (rv "rhs"))]
def maxDef : FunDef :=
  cc.fn2 "Max" (some (ptrT cc.name)) [] [ret (.cond (ltE "rhs" "lhs" cc.fs) (rv "lhs") (rv "rhs"))]
def updateMinDef : FunDef :=
  cc.fn2 "UpdateMin" (some (.scalar .bool)) [boolL "_r"] (updBody cc (ltE "rhs" "lhs" cc.fs))
def updateMaxDef : FunDef :=
  cc.fn2 "UpdateMax" (some (.scalar .bool)) [boolL "_r"] (updBody cc (ltE "lhs" "rhs" cc.fs))

def hashDef : FunDef :=
  { name := cc.fn "Hash", params := [("prev", .scalar .u32), ("rhs", ptrT cc.name)]
  , ret := some (.scalar .u32), locals := [u32L "_h"]
  , body := blk (set (lv "_h") (rv "prev") :: hashSS cc.fs ++ [ret (rv "_h")]) }

/-- The functions, as `amc` gates them. -/
def funs : List FunDef :=
  [cmpDef cc, eqDef cc]
  ++ (if cc.order then [ltDef cc, updateDef cc] else [])
  ++ (if cc.minmax then [minDef cc, maxDef cc, updateMinDef cc, updateMaxDef cc] else [])
  ++ (if cc.hash then [hashDef cc] else [])

end Amcc.Gen.Ccmp
