import Amcc.Templates.Ssim
import Amcc.Gen.Ccmp

/-!
# A ssim line into a new row (card `t6b`, row group `ssim-load`)

`amc`'s load path (`cpp/amc/global.cpp`, `tfunc_Global_InsertStrptrMaybe`;
`pool.cpp`, `tfunc_Pool_InsertMaybe`): a line is dispatched on its type tag,
read into a row, and the row is cross-referenced; when the row does not fit,
it goes back to the pool. `amc` reads into a value and copies it into the
new row (`InsertMaybe`); AMCC reads into the new row directly, so there is
no copy.

* `E *E_InsertStrptrMaybe(amcc_span s)`, for a `cfmt` ctype `E` with a root
  `Tpool`: `Alloc`, `E_ReadStrptrMaybe(row, s)`, then `E_XrefMaybe(row)`
  when `E` has cross-references; when either refuses, `Delete(row)` and
  `NULL`; else the row.
* `E *E_InsertMaybe(E *rhs)`, for a pooled ctype whose data fields are all
  scalar `Val`s: `Alloc`, every field of `rhs` copied into the new row,
  `XrefMaybe`; on refusal `Delete` and `NULL` (`amc`'s `InsertMaybe`).
* `bool <Root>_InsertStrptrMaybe(amcc_span s)`: the line's first word (after
  leading blanks, up to the next blank), compared with each table's tag in
  turn; the first that matches gets the line, and the answer is whether a
  row was made. No table's tag: `false`, nothing written.

The new row is `lhs` (the local the copy writes, as `Ccmp.copySS` names it).
-/

namespace Amcc.Gen.SsimLoad

open CSubset Amcc.Gen

/-- One table a line can go into: the element's C name, its tag (the
ctype's name in the line), the pool's `Alloc` and `Delete`, the element's
`XrefMaybe` if it has cross-references, and its scalar data fields (for
`InsertMaybe`; `none` when one is not a scalar `Val`). -/
structure Ld where
  elem : Ident
  tag : List UInt8
  al : Ident
  del : Ident
  xm : Option Ident
  cp : Option (List (Ident × ScalarTy)) := none
  ssim : Bool := true
  deriving Repr, Inhabited, DecidableEq

variable (l : Ld)

/-- `<E>_<op>` -/
def Ld.fn (op : String) : Ident := s!"{l.elem}_{op}"

/-- `if (_ok) _ok = XrefMaybe(lhs);`, when there is one. -/
def xrefSS : List Stmt :=
  match l.xm with
  | some x => [when (rv "_ok") [callTo "_ok" x [rv "lhs"]]]
  | none => []

/-- `if (!_ok) { Delete(lhs); return NULL; } return lhs;` -/
def tailSS : List Stmt :=
  [when (lnot (rv "_ok")) [call l.del [rv "lhs"], ret (nul l.elem)], ret (rv "lhs")]

/-- `InsertStrptrMaybe`'s body. -/
def insSS : List Stmt :=
  [callTo "lhs" l.al [], callTo "_ok" (Templates.Ssim.names l.elem).readStrptr [rv "lhs", rv "s"]]
  ++ xrefSS l ++ tailSS l

/-- `E *E_InsertStrptrMaybe(amcc_span s)` -/
def insDef : FunDef :=
  { name := l.fn "InsertStrptrMaybe", params := [("s", .span)], ret := some (ptrT l.elem)
  , locals := [ptrL "lhs" l.elem, boolL "_ok"], body := blk (insSS l) }

/-- `InsertMaybe`'s body: `_ok` starts `true`, so without an `XrefMaybe` the
row is kept. -/
def insMSS (fs : List (Ident × ScalarTy)) : List Stmt :=
  [callTo "lhs" l.al []] ++ Ccmp.copySS fs ++ [set (lv "_ok") (bl true)] ++ xrefSS l ++ tailSS l

/-- `E *E_InsertMaybe(E *rhs)` -/
def insMDef (fs : List (Ident × ScalarTy)) : FunDef :=
  { name := l.fn "InsertMaybe", params := [("rhs", ptrT l.elem)], ret := some (ptrT l.elem)
  , locals := [ptrL "lhs" l.elem, boolL "_ok"], body := blk (insMSS l fs) }

/-! ## The dispatch -/

private def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e
private def spanL (x : Ident) : LocalDef := { name := x, ty := .span, init := rv "s" }

/-- The local holding table `l`'s new row. -/
def Ld.loc : Ident := s!"_r_{l.elem}"

/-- `if (_a is tag) { _r_E = E_InsertStrptrMaybe(s); return _r_E != NULL; }` -/
def arm : Stmt :=
  when (Templates.Ssim.isBytes (rv "_a") l.tag)
    [callTo l.loc (l.fn "InsertStrptrMaybe") [rv "s"], ret (notNull l.loc l.elem)]

/-- The first word: blanks skipped, then up to the next blank. -/
def headSS : List Stmt :=
  [ callTo "_i" "ssim_skip_ws" [rv "s"]
  , setv "_t" (.spanSub (rv "s") (rv "_i") (.bin .sub (.spanLen (rv "s")) (rv "_i")))
  , callTo "_j" "ssim_find_ws" [rv "_t"]
  , setv "_a" (.spanSub (rv "_t") (u32l 0) (rv "_j")) ]

/-- `bool <Root>_InsertStrptrMaybe(amcc_span s)` -/
def dispDef (root : Ident) (ls : List Ld) : FunDef :=
  { name := s!"{root}_InsertStrptrMaybe", params := [("s", .span)], ret := some (.scalar .bool)
  , locals := [u32L "_i", u32L "_j", spanL "_t", spanL "_a"] ++ ls.map (fun l => ptrL l.loc l.elem)
  , body := blk (headSS ++ ls.map arm ++ [ret (bl false)]) }

/-- Every function, callees first. -/
def funs (root : Ident) (ls : List Ld) : List FunDef :=
  let ss := ls.filter (·.ssim)
  ls.filterMap (fun l => l.cp.map (insMDef l)) ++ ss.map insDef
  ++ (if ss.isEmpty then [] else [dispDef root ss])

end Amcc.Gen.SsimLoad
