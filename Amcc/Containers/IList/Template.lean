import Amcc.CSubset.Syntax
import Amcc.Codegen.Print

/-!
# `IList`: the template

An intrusive doubly linked list of `elem` rows, headed in a parent row given
by a pointer parameter (`par->head`, `par->tail`, `par->n`), linked through
the element's `next`/`prev`/`inl` fields. Parent by lvalue: the parent is any
struct the caller passes, so one template gives a FIFO per level (parent the
level row) and a list headed on the database (parent the database row).

Optionally the list keeps, on each element, a pointer back to its parent
(`back`), and on the parent the sum of a value field of its elements (`agg`):
insert adds the element's value, remove subtracts it, and `setVal` changes an
element's value and its parent's sum (`setValFn`, when both are present).

The statement lists are the multi-asset exchange's `listInsertTail` and
`listRemove` (`gen/DataLayer.lean`), with the back pointer and sum
statements it appends to the queue functions, in its order; for the
exchange's two lists the printed C is byte-identical to what it prints
(`Amcc/Containers/IList/Checks.lean`).

Locals and the element parameter have fixed names (`o`, `_old`, `_prev`,
`_next`, `_l`, `v`), from the reserved leading-underscore namespace where
they are the template's own; the parent parameter is the layout's.
-/

namespace Amcc.Containers.IList

open CSubset

/-- Where a list lives: the element struct and its link fields, the parent
struct, its parameter name and its head fields, the optional back pointer
and sum, and the function names. -/
structure Layout where
  elem   : Ident
  next   : Ident
  prev   : Ident
  inl    : Ident
  par    : Ident
  parVar : Ident
  head   : Ident
  tail   : Ident
  n      : Ident
  /-- The element's pointer to its parent. -/
  back   : Option Ident := none
  /-- The parent's sum field and the element's value field (`uint64_t`). -/
  agg    : Option (Ident × Ident) := none
  insertName : Ident
  removeName : Ident
  /-- The name of `setVal` (used when both `back` and `agg` are present). -/
  setValName : Ident := ""
  deriving Repr, DecidableEq

namespace Layout

variable (L : Layout)

def tE : Ty := .ptr (.strct L.elem)
def tP : Ty := .ptr (.strct L.par)
def vE : ValTy := .ptr (.strct L.elem)
def vP : ValTy := .ptr (.strct L.par)
def nullE : Expr := .null (.strct L.elem)
def nullP : Expr := .null (.strct L.par)

/-- `p->f` -/
def pf (p f : Ident) : LVal := .fld (.deref p) f
def rd (l : LVal) : Expr := .rd l
def set (l : LVal) (e : Expr) : Stmt := .assign l e
def ifte (c : Expr) (a b : List Stmt) : Stmt := .cond c (Stmt.block a) (Stmt.block b)
def ne (a b : Expr) : Expr := .bin .ne a b
def inc (l : LVal) : Stmt := set l (.bin .add (rd l) (.lit (.u32 1)))
def dec (l : LVal) : Stmt := set l (.bin .sub (rd l) (.lit (.u32 1)))

def hd : LVal := pf L.parVar L.head
def tl : LVal := pf L.parVar L.tail
def cnt : LVal := pf L.parVar L.n

/-- `listInsertTail`: link `o` after the tail. -/
def insertTailBody : List Stmt := [
  set (.var "_old") (rd L.tl),
  set (pf "o" L.next) L.nullE,
  set (pf "o" L.prev) (rd (.var "_old")),
  set (pf "o" L.inl) (.lit (.bool true)),
  ifte (ne (rd (.var "_old")) L.nullE) [set (pf "_old" L.next) (rd (.var "o"))] [set L.hd (rd (.var "o"))],
  set L.tl (rd (.var "o")),
  inc L.cnt]

/-- `listRemove`: unlink `o`. -/
def removeBody : List Stmt := [
  set (.var "_prev") (rd (pf "o" L.prev)),
  set (.var "_next") (rd (pf "o" L.next)),
  ifte (ne (rd (.var "_prev")) L.nullE) [set (pf "_prev" L.next) (rd (.var "_next"))]
    [set L.hd (rd (.var "_next"))],
  ifte (ne (rd (.var "_next")) L.nullE) [set (pf "_next" L.prev) (rd (.var "_prev"))]
    [set L.tl (rd (.var "_prev"))],
  set (pf "o" L.next) L.nullE, set (pf "o" L.prev) L.nullE, set (pf "o" L.inl) (.lit (.bool false)),
  dec L.cnt]

/-- After the insert: the back pointer, then the sum. -/
def insertExtra : List Stmt :=
  (match L.back with
   | some b => [set (pf "o" b) (rd (.var L.parVar))]
   | none => []) ++
  (match L.agg with
   | some (s, v) => [set (pf L.parVar s) (.bin .add (rd (pf L.parVar s)) (rd (pf "o" v)))]
   | none => [])

/-- After the remove: the sum, then the back pointer. -/
def removeExtra : List Stmt :=
  (match L.agg with
   | some (s, v) => [set (pf L.parVar s) (.bin .sub (rd (pf L.parVar s)) (rd (pf "o" v)))]
   | none => []) ++
  (match L.back with
   | some b => [set (pf "o" b) L.nullP]
   | none => [])

def localE (x : Ident) : LocalDef := { name := x, ty := L.vE, init := L.nullE }
def localP (x : Ident) : LocalDef := { name := x, ty := L.vP, init := L.nullP }

/-- `void <insert>(<par> *<parVar>, <elem> *o)`: link `o` at the tail. -/
def insertFn : FunDef :=
  { name := L.insertName, params := [(L.parVar, L.vP), ("o", L.vE)], ret := none,
    locals := [L.localE "_old"], body := Stmt.block (L.insertTailBody ++ L.insertExtra) }

/-- `void <remove>(<par> *<parVar>, <elem> *o)`: unlink `o`. -/
def removeFn : FunDef :=
  { name := L.removeName, params := [(L.parVar, L.vP), ("o", L.vE)], ret := none,
    locals := [L.localE "_prev", L.localE "_next"], body := Stmt.block (L.removeBody ++ L.removeExtra) }

/-- `void <setVal>(<elem> *o, uint64_t v)`: set `o`'s value; a listed
element's parent sum changes by the difference. -/
def setValFn (b s v : Ident) : FunDef :=
  { name := L.setValName, params := [("o", L.vE), ("v", .scalar .u64)], ret := none,
    locals := [L.localP "_l"],
    body := Stmt.block [
      Stmt.when (rd (pf "o" L.inl)) (Stmt.block [
        set (.var "_l") (rd (pf "o" b)),
        set (pf "_l" s) (.bin .add (.bin .sub (rd (pf "_l" s)) (rd (pf "o" v))) (rd (.var "v")))]),
      set (pf "o" v) (rd (.var "v"))] }

/-- The functions of a list: insert and remove, and `setVal` with a back
pointer and a sum. -/
def funs : List FunDef :=
  [L.insertFn, L.removeFn] ++
  match L.back, L.agg with
  | some b, some (s, v) => [L.setValFn b s v]
  | _, _ => []

end Layout

end Amcc.Containers.IList
