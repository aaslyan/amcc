import Amcc.CSubset.Syntax
import Amcc.Codegen.Print

/-!
# `OrdList`: the template

An ordered container of `elem` rows, unique keys: a red-black tree on the
key (parent pointers, null leaves, CLRS insert and delete fix-ups) threaded
by a doubly linked list in key order, both headed in a parent row passed as
a pointer parameter (`par->root`, `par->n`, `par->head`, `par->tail`).
`find` is a tree walk; `first`/`next` follow the list. Every walk is bounded
by the size `n` plus one, which bounds the tree's height; walks leave by
`return`.

**One template, both directions.** The layout's `wantSucc` says where a new
element goes in the list: before its in-order successor (`true`: the list
runs by ascending key) or before its predecessor (`false`: descending). The
multi-asset exchange's bids are the descending instance and its asks the
ascending one: the same template at the two values of one flag, computed
from the side, never chosen by a branch (`Checks.side`).

The statement lists are the exchange's generic `Tree` and its side insert
and remove (`gen/DataLayer.lean`), with the database parameter generalised
to the layout's parent; for the exchange's two sides the printed C is
byte-identical to what it prints (`Amcc/Containers/OrdList/Checks.lean`).
-/

namespace Amcc.Containers.OrdList

open CSubset

/-- Where an ordered list lives. -/
structure Layout where
  /-- Function prefix: functions are `<pfx>_insert`, `<pfx>_find`, … -/
  pfx    : String
  elem   : Ident
  par    : Ident
  /-- The parent's fields: tree root, size, list head and tail. -/
  root   : Ident
  cnt    : Ident
  head   : Ident
  tail   : Ident
  /-- The element's fields: key (`uint64_t`), tree links and colour, list
  links and flag. -/
  key    : Ident
  left   : Ident
  right  : Ident
  parent : Ident
  red    : Ident
  next   : Ident
  prev   : Ident
  inl    : Ident
  /-- `true`: the list runs by ascending key (a new element goes before its
  successor); `false`: descending (before its predecessor). -/
  wantSucc : Bool
  deriving Repr, DecidableEq

namespace Layout

variable (L : Layout)

def pf (p f : Ident) : LVal := .fld (.deref p) f
def rd (l : LVal) : Expr := .rd l
def var (x : Ident) : LVal := .var x
def set (l : LVal) (e : Expr) : Stmt := .assign l e
def blk (ss : List Stmt) : Stmt := Stmt.block ss
def when (c : Expr) (ss : List Stmt) : Stmt := Stmt.when c (blk ss)
def ifte (c : Expr) (a b : List Stmt) : Stmt := .cond c (blk a) (blk b)
def ne (a b : Expr) : Expr := .bin .ne a b
def eq (a b : Expr) : Expr := .bin .eq a b
def notE (a : Expr) : Expr := .un .lnot a
def lu32 (k : Nat) : Expr := .lit (.u32 k.toUInt32)
def lb (b : Bool) : Expr := .lit (.bool b)
def inc (l : LVal) : Stmt := set l (.bin .add (rd l) (lu32 1))
def dec (l : LVal) : Stmt := set l (.bin .sub (rd l) (lu32 1))

/-- The parent's parameter: always `db` (a name of the template's own). -/
def parVar : Ident := "db"

/-- The parent's field `f`: `db->f`. -/
def g (_L : Layout) (f : Ident) : LVal := pf parVar f
/-- A function of the parent: `par` is its first parameter. -/
def fnD (name : String) (params : List (String × ValTy)) (ret : Option ValTy)
    (locals : List LocalDef) (body : List Stmt) : FunDef :=
  { name := name, params := (parVar, .ptr (.strct L.par)) :: params, ret := ret,
    locals := locals, body := blk body }
/-- The parent argument of a call. -/
def dbA (_L : Layout) : Expr := .rd (.var parVar)

def nullL : Expr := .null (.strct L.elem)
def vL : ValTy := .ptr (.strct L.elem)
def localL (x : String) : LocalDef := { name := x, ty := L.vL, init := L.nullL }

end Layout

/-- `x` -/
def rv (x : String) : Expr := Layout.rd (Layout.var x)
/-- `x = y->fld` -/
def ld (x y fld : String) : Stmt := Layout.set (Layout.var x) (Layout.rd (Layout.pf y fld))
def callS (fn : String) (args : List Expr) : Stmt := .call none fn args
def callTo (x fn : String) (args : List Expr) : Stmt := .call (some x) fn args

/-! ## The tree -/

namespace Layout
variable (t : Layout)
open Layout (pf rd var set blk when ifte ne eq notE lu32 lb)

def st : Ident := t.elem
def tRoot : LVal := t.g t.root
def tCnt : LVal := t.g t.cnt

def nul : Expr := .null (.strct t.st)
def vT : ValTy := .ptr (.strct t.st)
def loc (x : String) : LocalDef := { name := x, ty := t.vT, init := t.nul }
def locs (xs : List String) : List LocalDef := xs.map t.loc
def f (n : String) : String := s!"{t.pfx}_{n}"
def kid : Bool → String | true => t.left | false => t.right
def rot (d : Bool) : String := t.f (if d then "rot_left" else "rot_right")

def isNull (x : String) : Expr := eq (rv x) t.nul
def notNull (x : String) : Expr := ne (rv x) t.nul

/-- `bound = cnt + 1`: no walk of the tree visits more nodes. -/
def setBound : Stmt := set (var "bound") (.bin .add (rd t.tCnt) (lu32 1))
def counters : List LocalDef := [LocalDef.zeroed "bound" .u32, LocalDef.zeroed "i" .u32]

/-- Rotate `x` towards hand `d` (`d = true`: left rotation). -/
def rotFn (d : Bool) : FunDef :=
  let up := t.kid (!d); let dn := t.kid d
  t.fnD (t.rot d) [("x", t.vT)] none (t.locs ["y", "b", "p", "pl"]) [
    ld "y" "x" up,
    ld "b" "y" dn,
    set (pf "x" up) (rv "b"),
    when (t.notNull "b") [set (pf "b" t.parent) (rv "x")],
    ld "p" "x" t.parent,
    set (pf "y" t.parent) (rv "p"),
    ifte (t.isNull "p") [set t.tRoot (rv "y")] [
      ld "pl" "p" t.left,
      ifte (eq (rv "pl") (rv "x")) [set (pf "p" t.left) (rv "y")]
        [set (pf "p" t.right) (rv "y")]],
    set (pf "y" dn) (rv "x"),
    set (pf "x" t.parent) (rv "y")]

/-- One hand of the insert fix-up, `p` being the `d`-hand child of `gp`. -/
def insFixHand (d : Bool) : List Stmt :=
  [ ld "u" "gp" (t.kid (!d)),
    set (var "ured") (lb false),
    when (t.notNull "u") [ld "ured" "u" t.red],
    ifte (rv "ured") [
      set (pf "p" t.red) (lb false), set (pf "u" t.red) (lb false),
      set (pf "gp" t.red) (lb true), set (var "z") (rv "gp")] [
      ld "pk" "p" (t.kid (!d)),
      when (eq (rv "z") (rv "pk")) [
        set (var "z") (rv "p"), callS (t.rot d) [t.dbA, rv "z"], ld "p" "z" t.parent],
      set (pf "p" t.red) (lb false), set (pf "gp" t.red) (lb true),
      callS (t.rot (!d)) [t.dbA, rv "gp"],
      .ret none]]

def insFixFn : FunDef :=
  t.fnD (t.f "ins_fix") [("z", t.vT)] none
    (t.locs ["p", "gp", "u", "pk", "gl"] ++ [LocalDef.zeroed "ured" .bool] ++ counters) [
    t.setBound,
    .forN "i" (.var "bound") (blk [
      ld "p" "z" t.parent,
      when (t.isNull "p") [.ret none],
      when (notE (rd (pf "p" t.red))) [.ret none],
      ld "gp" "p" t.parent,
      when (t.isNull "gp") [.ret none],
      ld "gl" "gp" t.left,
      ifte (eq (rv "p") (rv "gl")) (t.insFixHand true) (t.insFixHand false)])]

/-- Link `x` into the tree as a red leaf (its key not yet present); return
its in-order successor (`wantSucc`) or predecessor, NULL if none. -/
def placeFn (wantSucc : Bool) : FunDef :=
  let nb := if wantSucc then "succ" else "pred"
  t.fnD (t.f "place") [("x", t.vT)] (some t.vT) (t.locs ["cur", "nx", nb] ++ counters) [
    set (pf "x" t.left) t.nul, set (pf "x" t.right) t.nul,
    set (pf "x" t.parent) t.nul, set (pf "x" t.red) (lb true),
    set (var "cur") (rd t.tRoot),
    when (t.isNull "cur") [set t.tRoot (rv "x"), .ret (some t.nul)],
    t.setBound,
    .forN "i" (.var "bound") (blk [
      ifte (.bin .lt (rd (pf "x" t.key)) (rd (pf "cur" t.key))) (
        (if wantSucc then [set (var "succ") (rv "cur")] else []) ++ [
        ld "nx" "cur" t.left,
        when (t.isNull "nx") [
          set (pf "cur" t.left) (rv "x"), set (pf "x" t.parent) (rv "cur"),
          .ret (some (rv nb))]]) (
        (if wantSucc then [] else [set (var "pred") (rv "cur")]) ++ [
        ld "nx" "cur" t.right,
        when (t.isNull "nx") [
          set (pf "cur" t.right) (rv "x"), set (pf "x" t.parent) (rv "cur"),
          .ret (some (rv nb))]]),
      set (var "cur") (rv "nx")]),
    .ret (some (rv nb))]

/-- Replace subtree `u` by subtree `v` under `u`'s parent. -/
def transplantFn : FunDef :=
  t.fnD (t.f "transplant") [("u", t.vT), ("v", t.vT)] none (t.locs ["p", "pl"]) [
    ld "p" "u" t.parent,
    ifte (t.isNull "p") [set t.tRoot (rv "v")] [
      ld "pl" "p" t.left,
      ifte (eq (rv "pl") (rv "u")) [set (pf "p" t.left) (rv "v")]
        [set (pf "p" t.right) (rv "v")]],
    when (t.notNull "v") [set (pf "v" t.parent) (rv "p")]]

/-- The leftmost node of the subtree at `x` (non-null). -/
def minFn : FunDef :=
  t.fnD (t.f "min") [("x", t.vT)] (some t.vT) (t.locs ["cur", "nx"] ++ counters) [
    set (var "cur") (rv "x"),
    t.setBound,
    .forN "i" (.var "bound") (blk [
      ld "nx" "cur" t.left,
      when (t.isNull "nx") [.ret (some (rv "cur"))],
      set (var "cur") (rv "nx")]),
    .ret (some (rv "cur"))]

/-- `b = (x != NULL && x->red)` -/
def redOf (b x : String) : List Stmt :=
  [set (var b) (lb false), when (t.notNull x) [ld b x t.red]]

/-- One hand of the delete fix-up: `x` is the `d`-hand child of `xp`.

The two guards on the sibling `w` are unreachable in a red-black tree: `x`
carries an extra black, so its sibling subtree has black height at least one
and `w` is never NULL (CLRS 13.4), before or after the case-1 rotation. They
are there so the store proof (Phase 6a) needs only the search-tree shape, not
the colour invariant, to show every dereference is of a live row: on a
NULL sibling the fix-up stops and returns `x`, as at the loop's end. -/
def delFixHand (d : Bool) : List Stmt :=
  let near := t.kid d; let far := t.kid (!d)
  [ ld "w" "xp" far,
    when (t.isNull "w") [.ret (some (rv "x"))],
    when (rd (pf "w" t.red)) [
      set (pf "w" t.red) (lb false), set (pf "xp" t.red) (lb true),
      callS (t.rot d) [t.dbA, rv "xp"], ld "w" "xp" far],
    when (t.isNull "w") [.ret (some (rv "x"))],
    ld "wn" "w" near, ld "wf" "w" far] ++
  t.redOf "wnr" "wn" ++ t.redOf "wfr" "wf" ++
  [ ifte (.bin .land (notE (rv "wnr")) (notE (rv "wfr"))) [
      set (pf "w" t.red) (lb true),
      set (var "x") (rv "xp"), ld "xp" "x" t.parent] [
      when (notE (rv "wfr")) [
        set (pf "wn" t.red) (lb false), set (pf "w" t.red) (lb true),
        callS (t.rot (!d)) [t.dbA, rv "w"], ld "w" "xp" far, ld "wf" "w" far],
      set (pf "w" t.red) (rd (pf "xp" t.red)),
      set (pf "xp" t.red) (lb false),
      when (t.notNull "wf") [set (pf "wf" t.red) (lb false)],
      callS (t.rot d) [t.dbA, rv "xp"],
      .ret (some (rd t.tRoot))]]

/-- Restore the colouring after removing a black node; `x` (maybe null) took
its place under `xp`. Returns the node to paint black. -/
def delFixFn : FunDef :=
  t.fnD (t.f "del_fix") [("x", t.vT), ("xp", t.vT)] (some t.vT)
    (t.locs ["w", "wn", "wf", "xl"] ++
      [LocalDef.zeroed "xr" .bool, LocalDef.zeroed "wnr" .bool, LocalDef.zeroed "wfr" .bool] ++
      counters) [
    t.setBound,
    .forN "i" (.var "bound") (blk ([
      when (t.isNull "xp") [.ret (some (rv "x"))]] ++
      t.redOf "xr" "x" ++ [
      when (rv "xr") [.ret (some (rv "x"))],
      ld "xl" "xp" t.left,
      ifte (eq (rv "x") (rv "xl")) (t.delFixHand true) (t.delFixHand false)])),
    .ret (some (rv "x"))]

/-- Unlink `z` from the tree. -/
def removeFn : FunDef :=
  let tr := t.f "transplant"
  t.fnD (t.f "tree_remove") [("z", t.vT)] none
    (t.locs ["y", "x", "xp", "zl", "zr", "yp"] ++ [LocalDef.zeroed "yred" .bool]) [
    set (var "y") (rv "z"),
    ld "yred" "y" t.red,
    ld "zl" "z" t.left, ld "zr" "z" t.right,
    ifte (t.isNull "zl") [
      set (var "x") (rv "zr"), ld "xp" "z" t.parent, callS tr [t.dbA, rv "z", rv "zr"]] [
      ifte (t.isNull "zr") [
        set (var "x") (rv "zl"), ld "xp" "z" t.parent, callS tr [t.dbA, rv "z", rv "zl"]] [
        callTo "y" (t.f "min") [t.dbA, rv "zr"],
        ld "yred" "y" t.red,
        ld "x" "y" t.right,
        ld "yp" "y" t.parent,
        ifte (eq (rv "yp") (rv "z")) [set (var "xp") (rv "y")] [
          set (var "xp") (rv "yp"),
          callS tr [t.dbA, rv "y", rv "x"],
          set (pf "y" t.right) (rv "zr"),
          set (pf "zr" t.parent) (rv "y")],
        callS tr [t.dbA, rv "z", rv "y"],
        set (pf "y" t.left) (rv "zl"),
        set (pf "zl" t.parent) (rv "y"),
        set (pf "y" t.red) (rd (pf "z" t.red))]],
    when (notE (rv "yred")) [
      callTo "x" (t.f "del_fix") [t.dbA, rv "x", rv "xp"],
      when (t.notNull "x") [set (pf "x" t.red) (lb false)]],
    set (pf "z" t.left) t.nul, set (pf "z" t.right) t.nul,
    set (pf "z" t.parent) t.nul, set (pf "z" t.red) (lb false)]

/-- The element with key `k`, or NULL. -/
def findFn : FunDef :=
  t.fnD (t.f "find") [("k", .scalar .u64)] (some t.vT) (t.locs ["cur"] ++ counters) [
    set (var "cur") (rd t.tRoot),
    t.setBound,
    .forN "i" (.var "bound") (blk [
      when (t.isNull "cur") [.ret (some t.nul)],
      when (eq (rd (pf "cur" t.key)) (rv "k")) [.ret (some (rv "cur"))],
      ifte (.bin .lt (rv "k") (rd (pf "cur" t.key)))
        [ld "cur" "cur" t.left] [ld "cur" "cur" t.right]]),
    .ret (some t.nul)]

/-- Insert `x`, keeping the tree red-black; returns `place`'s neighbour.
The caller counts `x` in `cnt` first, so the walks' bound covers it. -/
def insertStmts (x : String) (nbOut : Option String) : List Stmt :=
  [ .call nbOut (t.f "place") [t.dbA, rv x],
    callS (t.f "ins_fix") [t.dbA, rv x],
    set (var "_r") (rd t.tRoot),
    set (pf "_r" t.red) (lb false)]

def funs (wantSucc : Bool) : List FunDef :=
  [t.rotFn true, t.rotFn false, t.insFixFn, t.placeFn wantSucc, t.transplantFn, t.minFn,
   t.delFixFn, t.removeFn, t.findFn]

end Layout


/-! ## The ordered list: insert and remove -/

namespace Layout
variable (t : Layout)
open Layout (pf rd var set blk when ifte ne eq notE lu32 lb inc dec)

/-- `<pfx>_insert(par, l)`: count `l`, link it into the tree, then into the
list before `place`'s neighbour (at the tail if none). -/
def sideInsertFn : FunDef :=
  let hd := t.g t.head; let tl := t.g t.tail; let cnt := t.g t.cnt
  let nullL := t.nullL
  t.fnD s!"{t.pfx}_insert" [("l", t.vL)] none
      [t.localL "pos", t.localL "prev", t.localL "t", t.localL "_r"] ([
      inc cnt] ++
      t.insertStmts "l" (some "pos") ++ [
      ifte (eq (rd (var "pos")) nullL) [
        set (var "t") (rd tl),
        set (pf "l" t.prev) (rd (var "t")),
        set (pf "l" t.next) nullL,
        ifte (ne (rd (var "t")) nullL) [set (pf "t" t.next) (rd (var "l"))]
          [set hd (rd (var "l"))],
        set tl (rd (var "l"))] [
        set (var "prev") (rd (pf "pos" t.prev)),
        set (pf "l" t.prev) (rd (var "prev")),
        set (pf "l" t.next) (rd (var "pos")),
        set (pf "pos" t.prev) (rd (var "l")),
        ifte (ne (rd (var "prev")) nullL) [set (pf "prev" t.next) (rd (var "l"))]
          [set hd (rd (var "l"))]],
      set (pf "l" t.inl) (lb true)])

/-- `<pfx>_remove(par, l)`: unlink `l` from the tree and the list, uncount it. -/
def sideRemoveFn : FunDef :=
  let hd := t.g t.head; let tl := t.g t.tail; let cnt := t.g t.cnt
  let nullL := t.nullL
  t.fnD s!"{t.pfx}_remove" [("l", t.vL)] none [t.localL "_prev", t.localL "_next"] [
      .call none s!"{t.pfx}_tree_remove" [t.dbA, rd (var "l")],
      set (var "_prev") (rd (pf "l" t.prev)),
      set (var "_next") (rd (pf "l" t.next)),
      ifte (ne (rd (var "_prev")) nullL) [set (pf "_prev" t.next) (rd (var "_next"))]
        [set hd (rd (var "_next"))],
      ifte (ne (rd (var "_next")) nullL) [set (pf "_next" t.prev) (rd (var "_prev"))]
        [set tl (rd (var "_prev"))],
      set (pf "l" t.next) nullL, set (pf "l" t.prev) nullL,
      set (pf "l" t.inl) (lb false),
      dec cnt]

/-- Every function of an ordered list, in the exchange's order. -/
def allFuns : List FunDef := t.funs t.wantSucc ++ [t.sideInsertFn, t.sideRemoveFn]

end Layout

end Amcc.Containers.OrdList
