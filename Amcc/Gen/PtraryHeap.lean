import Amcc.Gen.Ptrary

/-!
# A heap-like `Ptrary` (card `ptrary-rest`)

`amc`'s `heaplike:Y` (it requires `unique:Y`): every row in the array knows
its position, so `Remove` is O(1) — the last row moves into the hole. The
row keeps the flag `<xf>_in` (as a `unique:Y` array) and its position
`<xf>_idx : u32`, meaningful while the flag is set. `amc` keeps one
`i32 <xf>_idx` with `-1` for out; CSubset has no signed type, and a new row
is zero, which must read as out (`docs/DIVERGENCE.md`, card `ptrary-rest`).

* `Insert(row)`: when the flag is clear, `unique:Y`'s append, then the flag
  set and `idx := n` (the old count).
* `Remove(row)`: when the flag is set, it is cleared, the last row's `idx`
  becomes `row`'s, the last row goes into `row`'s slot, the count drops.
* `First()`, `Last()`: `elems[0]`, `elems[n - 1]`, `NULL` when empty.
* `RemoveFirst()`, `RemoveLast()`: `First()`/`Last()`, then `Remove` of it
  when not `NULL` (as AMCC's `Bheap.RemoveFirst`); the row, or `NULL`.

`Reserve`, `InsertMaybe`, `RemoveAll`, `Find`, `qFind`, `qLast`, `N`,
`EmptyQ`, `InAryQ` are `unique:Y`'s.
-/

namespace Amcc.Gen

open CSubset

namespace PtraryHeap

variable (c : FieldCtx)

open Ptrary (inF at_ arrL appendSS)

/-- The row's position in the array. -/
def idxF := c.xfN "idx"

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none [u32L "_n", arrL c "_a"]
    [when (lnot (rf "row" (inF c)))
      (appendSS c ++ [set (fx "row" (inF c)) (bl true), set (fx "row" (idxF c)) (rv "_n")])]

/-- The O(1) remove: the last row into the hole. -/
def removeSS : List Stmt :=
  [ set (fx "row" (inF c)) (bl false)
  , set (lv "_n") (c.rpf "n")
  , set (lv "_a") (c.rpf "elems")
  , set (lv "_j") (sub (rv "_n") (u32l 1))
  , set (lv "_i") (rf "row" (idxF c))
  , set (lv "_e") (.rd (at_ "_a" "_j"))
  , set (fx "_e" (idxF c)) (rv "_i")
  , set (at_ "_a" "_i") (rv "_e")
  , set (c.pf "n") (rv "_j") ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none [u32L "_n", u32L "_i", u32L "_j", arrL c "_a", ptrL "_e" c.elem]
    [when (rf "row" (inF c)) (removeSS c)]

def firstDef : FunDef :=
  c.fnP "First" [] (some c.eT) [u32L "_i", arrL c "_a"]
    [ when (eq (c.rpf "n") (u32l 0)) [ret c.enul]
    , set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_i")) ]

def lastDef : FunDef :=
  c.fnP "Last" [] (some c.eT) [u32L "_i", arrL c "_a"]
    [ when (eq (c.rpf "n") (u32l 0)) [ret c.enul]
    , set (lv "_i") (sub (c.rpf "n") (u32l 1)), set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_i")) ]

/-- `RemoveFirst`/`RemoveLast`: the row `op` names, removed when there is one. -/
def removeEndDef (name op : String) : FunDef :=
  c.fnP name [] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn op) c.args
    , when (notNull "_r" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_r"])]
    , ret (rv "_r") ]

def removeFirstDef : FunDef := removeEndDef c "RemoveFirst" "First"
def removeLastDef : FunDef := removeEndDef c "RemoveLast" "Last"

def emit : Emit where
  ownerFields := [(c.pfN "elems", .ptr (Ptrary.arrTy c)), (c.pfN "n", .scalar .u32), (c.pfN "max", .scalar .u32)]
  elemFields := [(inF c, .scalar .bool), (idxF c, .scalar .u32)]
  funs := [Ptrary.reserveDef c, insertDef c, Ptrary.insertMaybeDef c, removeDef c, Ptrary.removeAllDef c true,
    Ptrary.findDef c, Ptrary.qFindDef c, Ptrary.qLastDef c, Ptrary.nDef c, Ptrary.emptyQDef c, Ptrary.inAryQDef c,
    firstDef c, lastDef c, removeFirstDef c, removeLastDef c]

end PtraryHeap

/-- One heap-like `Ptrary` field (the proofs' handle, `Amcc/Gen/PtraryH.lean`). -/
structure PtraryC.Ph where
  c : FieldCtx
  deriving Repr

end Amcc.Gen
