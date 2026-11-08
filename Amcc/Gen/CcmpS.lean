import Amcc.Gen.Ccmp
import Amcc.Gen.Fcmp

/-!
# A ctype's comparison with string fields (card `t6b`, `fcmp`)

Card `t5c`'s `ccmp` ctype compares scalar fields in one expression
(`Gen/Ccmp.lean`). With an `rpascal` `Smallstr` field among them, `amc`
compares the strings with `strptr_Cmp`, or with the field's own `Cmp` when it
has a `dmmeta.fcmp` (`cpp/amc/ctype.cpp`, `tfunc_Ctype_Cmp`). A string needs
a loop, so the functions here first run `span_cmp` once per string field
(`Gen/Fcmp.lean`), into `_s_<f>`, and then return one expression over the
fields in declaration order, as `t5c`'s does: a scalar field compares its two
values, a string field reads `_s_<f>` (`0` below, `1` equal, `2` above).

* `u8 Cmp(lhs, rhs)`: `0`, `1` or `2`, the first field that differs deciding.
* `bool Eq(lhs, rhs)`: no field differs (a string with `casesens:N` compares
  without case, so `Eq` is `Cmp == 1`; `amc`'s `Eq` compares the bytes).
* `bool Lt(lhs, rhs)` (`order:Y`): `Cmp == 0`.
* `C *Min(lhs, rhs)`, `C *Max(lhs, rhs)` (`minmax:Y`): the pointer `Lt`
  chooses, as `t5c`'s.

`Update`, `UpdateMin`, `UpdateMax` (a string is copied by a loop) and `Hash`
are not generated for a ctype with a string field.
-/

namespace Amcc.Gen.CcmpS

open CSubset Amcc.Gen

/-- How a field compares: a scalar, or a string (folding case when `ci`). -/
inductive FK where
  | val (t : ScalarTy)
  | str (ci : Bool)
  deriving Repr, Inhabited, DecidableEq

/-- A `ccmp` ctype with at least one string field. -/
structure Cs where
  name : Ident
  fs : List (Ident × FK)
  order : Bool := false
  minmax : Bool := false
  deriving Repr, Inhabited, DecidableEq

variable (cs : Cs)

def Cs.fn (op : String) : Ident := s!"{cs.name}_{op}"

/-- A string field's verdict, `_s_<f>`. -/
def sloc (f : Ident) : Ident := s!"_s_{f}"

/-- `_s_f = span_cmp(lhs->f, rhs->f, ci);` for each string field, in order. -/
def callsSS : List (Ident × FK) → List Stmt
  | [] => []
  | (_, .val _) :: fs => callsSS fs
  | (f, .str ci) :: fs =>
    callTo (sloc f) "span_cmp" [Fcmp.strOf "lhs" f, Fcmp.strOf "rhs" f, bl ci] :: callsSS fs

/-- The string fields' locals. -/
def slocals : List (Ident × FK) → List LocalDef
  | [] => []
  | (_, .val _) :: fs => slocals fs
  | (f, .str _) :: fs => LocalDef.zeroed (sloc f) .u8 :: slocals fs

/-- Field `x` below in `lhs` (`sw = false`), or in `rhs` (`sw = true`). -/
def ltF (sw : Bool) : Ident × FK → Expr
  | (f, .val _) => if sw then lt (Ccmp.fv "rhs" f) (Ccmp.fv "lhs" f) else lt (Ccmp.fv "lhs" f) (Ccmp.fv "rhs" f)
  | (f, .str _) => eq (rv (sloc f)) (Fcmp.u8l (if sw then 2 else 0))

/-- Field `x` equal. -/
def eqF : Ident × FK → Expr
  | (f, .val _) => eq (Ccmp.fv "lhs" f) (Ccmp.fv "rhs" f)
  | (f, .str _) => eq (rv (sloc f)) (Fcmp.u8l 1)

/-- The three-way comparison, as one expression. -/
def cmpE : List (Ident × FK) → Expr
  | [] => Fcmp.u8l 1
  | x :: fs => .cond (ltF false x) (Fcmp.u8l 0) (.cond (ltF true x) (Fcmp.u8l 2) (cmpE fs))

/-- Every field equal. -/
def eqE : List (Ident × FK) → Expr
  | [] => bl true
  | x :: fs => land (eqF x) (eqE fs)

/-- The strict order: `lhs` below `rhs` (`sw = false`), or above. -/
def ltE (sw : Bool) : List (Ident × FK) → Expr
  | [] => bl false
  | x :: fs => lor (ltF sw x) (land (eqF x) (ltE sw fs))

def fn2 (op : String) (r : ValTy) (e : Expr) : FunDef :=
  { name := cs.fn op, params := [("lhs", ptrT cs.name), ("rhs", ptrT cs.name)], ret := some r
  , locals := slocals cs.fs, body := blk (callsSS cs.fs ++ [ret e]) }

def cmpDef : FunDef := fn2 cs "Cmp" (.scalar .u8) (cmpE cs.fs)
def eqDef : FunDef := fn2 cs "Eq" (.scalar .bool) (eqE cs.fs)
def ltDef : FunDef := fn2 cs "Lt" (.scalar .bool) (ltE false cs.fs)
def minDef : FunDef := fn2 cs "Min" (ptrT cs.name) (.cond (ltE false cs.fs) (rv "lhs") (rv "rhs"))
def maxDef : FunDef := fn2 cs "Max" (ptrT cs.name) (.cond (ltE true cs.fs) (rv "lhs") (rv "rhs"))

/-- The functions, as `amc` gates them (`span_cmp` comes before). -/
def funs : List FunDef :=
  [cmpDef cs, eqDef cs]
  ++ (if cs.order then [ltDef cs] else [])
  ++ (if cs.minmax then [minDef cs, maxDef cs] else [])

end Amcc.Gen.CcmpS
