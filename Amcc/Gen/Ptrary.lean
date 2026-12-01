import Amcc.Gen.Seq

/-!
# `Ptrary`: an array of row pointers (card `ptrary`)

`amc`'s `Ptrary` (`cpp/amc/ptrary.cpp`): on the owner a heap block of
element pointers `<f>_elems`, with `<f>_n` used and `<f>_max` allocated;
the pointers are kept in insertion order. A `unique:Y` array keeps a flag
`<xf>_in` on the element, so that a row is in it at most once; a
`unique:N` one keeps nothing on the element, and a row may be in it more
than once.

* `Reserve(k)`: when `n + k` passes `max`, grow to `max(2·max, 4)` (`amc`'s
  rule: one doubling) by allocate, copy, free; a refused allocation traps
  (`amc`: `FatalErrorExit`). The same code as `Bheap`'s.
* `Insert(row)`: `Reserve(1)`, then `row` appended. `unique:Y`: only when its
  flag is clear, and the flag is set.
* `InsertMaybe(row)` (`unique:Y`): whether the flag was clear, and `Insert`.
* `ScanInsertMaybe(row)` (`unique:N`): a scan for `row`; when it is not
  there, `Insert`; whether it was not.
* `Remove(row)`: every occurrence of `row` taken out, the others keeping
  their order. `unique:Y`: only when its flag is set, and the flag cleared.
  `amc` scans backward for the one occurrence and shifts what follows; the
  compaction here leaves the same array (`docs/DIVERGENCE.md`, card `ptrary`).
* `RemoveAll()`: `n := 0`; `unique:Y`: every row's flag cleared first.
* `Find(i)`: `elems[i]`, or `NULL` past `n`. `qFind(i)`: unchecked.
  `qLast()`: `elems[n - 1]`, unchecked. `N`, `EmptyQ`, `InAryQ` (`unique:Y`).
-/

namespace Amcc.Gen

open CSubset

namespace Ptrary

variable (c : FieldCtx) (uniq : Bool)

/-- The membership flag a `unique:Y` array keeps on the element: `<xf>_in`,
the name every AMCC index's flag has, so that `Unxref` tests it as it tests
the others (card `ptrary-rest`; `amc`: `<xf>_in_ary`). -/
def inF := c.xfN "in"
def arrTy : Ty := .arr (.ptr (.strct c.elem)) heapBound
def arrL (x : Ident) : LocalDef := { name := x, ty := .ptr (arrTy c), init := .null (arrTy c) }
def at_ (a i : Ident) : LVal := .idx (.deref a) (.var i)

def reserveDef : FunDef :=
  c.fnP "Reserve" [("n", .scalar .u32)] none [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", arrL c "_ob", arrL c "_nb"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (rv "_old") (add (c.rpf "n") (rv "n")))
      [ set (lv "_nm") (add (rv "_old") (rv "_old"))
      , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
      , .alloc "_nb" (arrTy c) (some (.var "_nm"))
      , when (eq (rv "_nb") (.null (arrTy c))) [.trap trapNoMem]
      , set (lv "_ob") (c.rpf "elems")
      , set (lv "_cnt") (c.rpf "n")
      , .forN "_i" (.var "_cnt") (set (at_ "_nb" "_i") (.rd (at_ "_ob" "_i")))
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "elems") (rv "_nb")
      , set (c.pf "max") (rv "_nm") ] ]

/-- The append, after the flag test. -/
def appendSS : List Stmt :=
  [ when (le (c.rpf "max") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
  , set (lv "_n") (c.rpf "n")
  , set (lv "_a") (c.rpf "elems")
  , set (at_ "_a" "_n") (rv "row")
  , set (c.pf "n") (add (rv "_n") (u32l 1)) ]

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none [u32L "_n", arrL c "_a"]
    (if uniq then [when (lnot (rf "row" (inF c))) (appendSS c ++ [set (fx "row" (inF c)) (bl true)])]
     else appendSS c)

/-- `bool InsertMaybe(row)` (`unique:Y`). -/
def insertMaybeDef : FunDef :=
  c.fnP "InsertMaybe" [("row", c.eT)] (some (.scalar .bool)) [boolL "_r"]
    [ set (lv "_r") (lnot (rf "row" (inF c)))
    , call (c.fn "Insert") (c.args ++ [rv "row"])
    , ret (rv "_r") ]

/-- `bool ScanInsertMaybe(row)` (`unique:N`). -/
def scanInsertMaybeDef : FunDef :=
  c.fnP "ScanInsertMaybe" [("row", c.eT)] (some (.scalar .bool)) [u32L "_n", u32L "_i", arrL c "_a", boolL "_f"]
    [ set (lv "_n") (c.rpf "n")
    , set (lv "_a") (c.rpf "elems")
    , .forN "_i" (.var "_n") (blk [when (eq (.rd (at_ "_a" "_i")) (rv "row")) [set (lv "_f") (bl true)]])
    , when (lnot (rv "_f")) [call (c.fn "Insert") (c.args ++ [rv "row"])]
    , ret (lnot (rv "_f")) ]

/-- The compaction: every entry but `row`, in order, to the front. -/
def compactSS : List Stmt :=
  [ set (lv "_n") (c.rpf "n")
  , set (lv "_a") (c.rpf "elems")
  , .forN "_i" (.var "_n") (blk
      [ set (lv "_e") (.rd (at_ "_a" "_i"))
      , when (ne (rv "_e") (rv "row")) [set (at_ "_a" "_j") (rv "_e"), set (lv "_j") (add (rv "_j") (u32l 1))] ])
  , set (c.pf "n") (rv "_j") ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none [u32L "_n", u32L "_i", u32L "_j", arrL c "_a", ptrL "_e" c.elem]
    (if uniq then [when (rf "row" (inF c)) ([set (fx "row" (inF c)) (bl false)] ++ compactSS c)]
     else compactSS c)

def removeAllDef : FunDef :=
  if uniq then
    c.fnP "RemoveAll" [] none [u32L "_n", u32L "_i", arrL c "_a", ptrL "_e" c.elem]
      [ set (lv "_n") (c.rpf "n")
      , set (lv "_a") (c.rpf "elems")
      , .forN "_i" (.var "_n") (blk [set (lv "_e") (.rd (at_ "_a" "_i")), set (fx "_e" (inF c)) (bl false)])
      , set (c.pf "n") (u32l 0) ]
  else c.fnP "RemoveAll" [] none [] [set (c.pf "n") (u32l 0)]

def findDef : FunDef :=
  c.fnP "Find" [("i", .scalar .u32)] (some c.eT) [u32L "_i", arrL c "_a"]
    [ when (le (c.rpf "n") (rv "i")) [ret c.enul]
    , set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_i")) ]

def qFindDef : FunDef :=
  c.fnP "qFind" [("i", .scalar .u32)] (some c.eT) [u32L "_i", arrL c "_a"]
    [set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_i"))]

def qLastDef : FunDef :=
  c.fnP "qLast" [] (some c.eT) [u32L "_i", arrL c "_a"]
    [set (lv "_i") (sub (c.rpf "n") (u32l 1)), set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_i"))]

def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]

def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "n") (u32l 0))]

def inAryQDef : FunDef := c.fnR "InAryQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (inF c))]

def emit : Emit where
  ownerFields := [(c.pfN "elems", .ptr (arrTy c)), (c.pfN "n", .scalar .u32), (c.pfN "max", .scalar .u32)]
  elemFields := if uniq then [(inF c, .scalar .bool)] else []
  funs := [reserveDef c, insertDef c uniq]
    ++ (if uniq then [insertMaybeDef c] else [scanInsertMaybeDef c])
    ++ [removeDef c uniq, removeAllDef c uniq, findDef c, qFindDef c, qLastDef c, nDef c, emptyQDef c]
    ++ (if uniq then [inAryQDef c] else [])

end Ptrary

/-- One `Ptrary` field: its context and its uniqueness (the proofs'
handle, `Amcc/Gen/PtraryC.lean`). -/
structure PtraryC.Pa where
  c : FieldCtx
  uniq : Bool
  deriving Repr

end Amcc.Gen
