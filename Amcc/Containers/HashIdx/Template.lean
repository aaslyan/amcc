import Amcc.CSubset.Syntax
import Amcc.Codegen.Print

/-!
# `HashIdx`: the template

An index of `elem` rows by a `uint64_t` key: a table of `S` slots (`S` a
power of two, `S = mask + 1`), each a row or `NULL`, in a heap block the
parent row points at (`db->tab`), with linear probing from a row's home slot
`hash & mask`. The hash is the caller's, passed in and stored in the row by
the insert. The count `db->n` stays below `S`, so a probe meets a `NULL`
slot within `n + 1` steps; every loop has that bound and leaves by `return`.
Remove is Knuth's backward shift (TAOCP 6.4, Algorithm R): no tombstones.

The statement lists are the multi-asset exchange's `indexFns`
(`gen/DataLayer.lean`), over a layout; for the exchange's order index the
printed C is byte-identical to what it prints (`Checks.lean`). The table's
type bound (`tabLen`) is the largest table the program may hold; the
evaluator checks every subscript against the block's actual length.
-/

namespace Amcc.Containers.HashIdx

open CSubset

/-- Where an index lives. -/
structure Layout where
  /-- Function prefix: `<pfx>_find`, `<pfx>_slot`, `<pfx>_insert`, `<pfx>_remove`. -/
  pfx    : String
  elem   : Ident
  par    : Ident
  /-- The row's key (`uint64_t`), stored hash (`uint32_t`) and flag. -/
  key    : Ident
  hash   : Ident
  inl    : Ident
  /-- The parent's table pointer, mask and count. -/
  tab    : Ident
  mask   : Ident
  n      : Ident
  /-- The table type's bound: the largest table. -/
  tabLen : Nat
  /-- The trap a refused table allocation stops with (fail-stop). -/
  trapCode : Nat := 5
  deriving Repr, DecidableEq

namespace Layout

variable (L : Layout)

def pf (p f : Ident) : LVal := .fld (.deref p) f
def rd (l : LVal) : Expr := .rd l
def var (x : Ident) : LVal := .var x
def set (l : LVal) (e : Expr) : Stmt := .assign l e
def blk (ss : List Stmt) : Stmt := Stmt.block ss
def when (c : Expr) (ss : List Stmt) : Stmt := Stmt.when c (blk ss)
def eq (a b : Expr) : Expr := .bin .eq a b
def lu32 (k : Nat) : Expr := .lit (.u32 k.toUInt32)
def lb (b : Bool) : Expr := .lit (.bool b)
def inc (l : LVal) : Stmt := set l (.bin .add (rd l) (lu32 1))
def dec (l : LVal) : Stmt := set l (.bin .sub (rd l) (lu32 1))

/-- The parent's parameter: always `db`. -/
def parVar : Ident := "db"
/-- `db->f` -/
def g (_L : Layout) (f : Ident) : LVal := pf parVar f
def dbA (_L : Layout) : Expr := .rd (.var parVar)
def fnD (name : String) (params : List (String × ValTy)) (ret : Option ValTy)
    (locals : List LocalDef) (body : List Stmt) : FunDef :=
  { name := name, params := (parVar, .ptr (.strct L.par)) :: params, ret := ret,
    locals := locals, body := blk body }
def f (n : String) : String := s!"{L.pfx}_{n}"

def tO : Ty := .ptr (.strct L.elem)
def vO : ValTy := .ptr (.strct L.elem)
def nullO : Expr := .null (.strct L.elem)
def localO (x : String) : LocalDef := { name := x, ty := L.vO, init := L.nullO }
def vTab : ValTy := .ptr (.arr L.tO L.tabLen)
def localTab (x : String) : LocalDef := { name := x, ty := L.vTab, init := .null (.arr L.tO L.tabLen) }
def localU (x : String) : LocalDef := LocalDef.zeroed x .u32
/-- `(*t)[i]` -/
def slotAt (i : String) : LVal := .idx (.deref "t") (.var i)

def rvx (x : String) : Expr := rd (var x)
def maskE (e : Expr) : Expr := .bin .band e (rvx "mk")
/-- `i = (i + 1) & mk;` -/
def stepS (i : String) : Stmt := set (var i) (maskE (.bin .add (rvx i) (lu32 1)))
def tabLocals : List Stmt := [set (var "t") (rd (L.g L.tab)), set (var "mk") (rd (L.g L.mask))]
def setBoundI : Stmt := set (var "bound") (.bin .add (rd (L.g L.n)) (lu32 1))

/-- `<pfx>_find(db, k, hv)`: the row of key `k` (whose hash is `hv`), or NULL. -/
def findFn : FunDef :=
  L.fnD (L.f "find") [("k", .scalar .u64), ("hv", .scalar .u32)] (some L.vO)
    [L.localTab "t", localU "mk", localU "i", localU "bound", localU "it", L.localO "p"] (L.tabLocals ++ [
    set (var "i") (maskE (rvx "hv")),
    L.setBoundI,
    .forN "it" (.var "bound") (blk [
      set (var "p") (rd (slotAt "i")),
      when (eq (rvx "p") L.nullO) [.ret (some L.nullO)],
      when (eq (rd (pf "p" L.key)) (rvx "k")) [.ret (some (rvx "p"))],
      stepS "i"]),
    .ret (some L.nullO)])

/-- `<pfx>_slot(db, o)`: the slot holding the indexed row `o`. -/
def slotFn : FunDef :=
  L.fnD (L.f "slot") [("o", L.vO)] (some (.scalar .u32))
    [L.localTab "t", localU "mk", localU "i", localU "bound", localU "it"] (L.tabLocals ++ [
    set (var "i") (maskE (rd (pf "o" L.hash))),
    L.setBoundI,
    .forN "it" (.var "bound") (blk [
      when (eq (rd (slotAt "i")) (rvx "o")) [.ret (some (rvx "i"))],
      stepS "i"]),
    .ret (some (rvx "i"))])

/-- `<pfx>_insert(db, o, hv)`: `o` (not indexed, its key not indexed) into the
first free slot from its home slot. -/
def insertFn : FunDef :=
  L.fnD (L.f "insert") [("o", L.vO), ("hv", .scalar .u32)] none
    [L.localTab "t", localU "mk", localU "i", localU "bound", localU "it"] ([
    set (pf "o" L.hash) (rvx "hv"),
    set (pf "o" L.inl) (lb true)] ++ L.tabLocals ++ [
    set (var "i") (maskE (rvx "hv")),
    L.setBoundI,
    inc (L.g L.n),
    .forN "it" (.var "bound") (blk [
      when (eq (rd (slotAt "i")) L.nullO) [set (slotAt "i") (rvx "o"), .ret none],
      stepS "i"])])

/-- `<pfx>_remove(db, o)`: clear `o`'s slot and shift back every row after it
whose probe passes the hole, up to the next `NULL`. -/
def removeFn : FunDef :=
  L.fnD (L.f "remove") [("o", L.vO)] none
    [L.localTab "t", localU "mk", localU "hole", localU "j", localU "h", localU "bound",
     localU "it", L.localO "q"] ([
    .call (some "hole") (L.f "slot") [L.dbA, rvx "o"],
    set (pf "o" L.inl) (lb false),
    dec (L.g L.n)] ++ L.tabLocals ++ [
    set (var "j") (rvx "hole"),
    L.setBoundI,
    .forN "it" (.var "bound") (blk [
      stepS "j",
      set (var "q") (rd (slotAt "j")),
      when (eq (rvx "q") L.nullO) [set (slotAt "hole") L.nullO, .ret none],
      set (var "h") (maskE (rd (pf "q" L.hash))),
      when (.bin .le (maskE (.bin .sub (rvx "j") (rvx "hole"))) (maskE (.bin .sub (rvx "j") (rvx "h"))))
        [set (slotAt "hole") (rvx "q"), set (var "hole") (rvx "j")]])])

/-- The index's functions, in the exchange's order (a presized table). -/
def funs : List FunDef := [L.findFn, L.slotFn, L.insertFn, L.removeFn]

/-! ## A growing table

The insert doubles the table when it is half full: `n > mask >> 1`, so after
the insert the load is at most one half. The probe of the presized insert
is `<pfx>_place`; `<pfx>_put` is the same probe without the row's hash, flag
and count (the rehash puts rows that already have them). The first table
(16 slots) is `<pfx>_init`'s. A refused allocation traps (`trapCode`). -/

def ne (a b : Expr) : Expr := .bin .ne a b
def nullTab : Expr := .null (.arr L.tO L.tabLen)
def tTab : Ty := .arr L.tO L.tabLen

/-- `<pfx>_place(db, o, hv)`: the presized insert. -/
def placeFn : FunDef := { L.insertFn with name := L.f "place" }

/-- `<pfx>_put(db, o)`: `o` into the first free slot from its home slot. -/
def putFn : FunDef :=
  L.fnD (L.f "put") [("o", L.vO)] none
    [L.localTab "t", localU "mk", localU "i", localU "bound", localU "it"] (L.tabLocals ++ [
    set (var "i") (maskE (rd (pf "o" L.hash))),
    L.setBoundI,
    .forN "it" (.var "bound") (blk [
      when (eq (rd (slotAt "i")) L.nullO) [set (slotAt "i") (rvx "o"), .ret none],
      stepS "i"])])

/-- `<pfx>_grow(db)`: a table twice the size, every row put into it, the old
one freed. -/
def growFn : FunDef :=
  L.fnD (L.f "grow") [] none
    [L.localTab "old", L.localTab "t", localU "os", localU "ns", localU "i", L.localO "p"] [
    set (var "old") (rd (L.g L.tab)),
    set (var "os") (.bin .add (rd (L.g L.mask)) (lu32 1)),
    set (var "ns") (.bin .add (rvx "os") (rvx "os")),
    .alloc "t" L.tTab (some (.var "ns")),
    when (eq (rvx "t") L.nullTab) [.trap L.trapCode],
    set (L.g L.tab) (rvx "t"),
    set (L.g L.mask) (.bin .sub (rvx "ns") (lu32 1)),
    .forN "i" (.var "os") (blk [
      set (var "p") (rd (.idx (.deref "old") (.var "i"))),
      when (ne (rvx "p") L.nullO) [.call none (L.f "put") [L.dbA, rvx "p"]]]),
    .free "old" L.tTab]

/-- `<pfx>_insert(db, o, hv)`, growing: double a half-full table, then place. -/
def insertGrowFn : FunDef :=
  L.fnD (L.f "insert") [("o", L.vO), ("hv", .scalar .u32)] none [] [
    when (.bin .lt (.bin .shr (rd (L.g L.mask)) (lu32 1)) (rd (L.g L.n)))
      [.call none (L.f "grow") [L.dbA]],
    .call none (L.f "place") [L.dbA, rvx "o", rvx "hv"]]

/-- `<pfx>_init(db)`: the first table, 16 empty slots; no row. -/
def initFn : FunDef :=
  L.fnD (L.f "init") [] none [L.localTab "t"] [
    .alloc "t" L.tTab (some (.lit 16)),
    when (eq (rvx "t") L.nullTab) [.trap L.trapCode],
    set (L.g L.tab) (rvx "t"),
    set (L.g L.mask) (lu32 15),
    set (L.g L.n) (lu32 0)]

/-- A growing index's functions, callees first. -/
def growFuns : List FunDef :=
  [L.findFn, L.slotFn, L.placeFn, L.putFn, L.growFn, L.insertGrowFn, L.removeFn, L.initFn]

end Layout

end Amcc.Containers.HashIdx
