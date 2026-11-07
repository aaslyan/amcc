import Amcc.Gen.Seq

/-!
# `Bheap`: the rest of `amc`'s functions (card `bheap-rest`)

`amc`'s `cpp/amc/bheap.cpp` past what `Amcc/Gen/Seq.lean` emits:

* `ElemLt(a, b)`, `ElemLtval(a, k)`: the key comparisons (no parent).
* `EmptyQ()`: `n == 0`.
* `RemoveAll()`: every row's flag cleared, `n = 0`; the array stays.
* `Reheap(row)`: a row not in the heap goes in (`Insert`); a row in it whose
  key changed is moved: `Upheap` from its `idx`, `Downheap` if that did not
  move it, then its `idx` and slot. Returns its position.
* `ReheapFirst()`: `Reheap` of the first row; `0` on an empty heap.
* `Set(row, k)`: the key written, then `Reheap` if the field's `inscond`
  holds of the row, `Remove` otherwise (around which the old key is put
  back: `Remove` does not read it). `SetIfBetter(row, k)`: `Set` unless
  the row is in the heap with a key below `k`.
* `Dealloc()`: `RemoveAll`, the block freed, no block.

`emitAll` is `Bheap.emit` with these appended.
-/

namespace Amcc.Gen.Bheap

open CSubset

variable (c : FieldCtx) (key : Ident)

/-- `bool ElemLt(a, b)`: `a`'s key below `b`'s. -/
def elemLtDef : FunDef :=
  c.fnR "ElemLt" [("a", c.eT), ("b", c.eT)] (some (.scalar .bool)) [] [ret (lt (rf "a" key) (rf "b" key))]

/-- `bool ElemLtval(a, k)`: `a`'s key below `k`. -/
def elemLtvalDef (kt : ScalarTy) : FunDef :=
  c.fnR "ElemLtval" [("a", c.eT), ("b", .scalar kt)] (some (.scalar .bool)) [] [ret (lt (rf "a" key) (rv "b"))]

def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "n") (u32l 0))]

def removeAllDef : FunDef :=
  c.fnP "RemoveAll" [] none [u32L "_n", u32L "_i", arrL c "_a", ptrL "_e" c.elem]
    [ set (lv "_n") (c.rpf "n")
    , set (lv "_a") (c.rpf "elems")
    , .forN "_i" (.var "_n") (blk [set (lv "_e") (.rd (at_ "_a" "_i")), set (fx "_e" (inF c)) (bl false)])
    , set (c.pf "n") (u32l 0) ]

/-- `Reheap`'s statements for a row in the heap. -/
def reheapInSS : List Stmt :=
  [ set (lv "_old") (rf "row" (idxF c))
  , callTo "_ni" (c.fn "Upheap") (c.args ++ [rv "row", rv "_old"])
  , when (eq (rv "_ni") (rv "_old")) [callTo "_ni" (c.fn "Downheap") (c.args ++ [rv "row", rv "_old"])]
  , set (fx "row" (idxF c)) (rv "_ni")
  , set (lv "_a") (c.rpf "elems")
  , set (at_ "_a" "_ni") (rv "row")
  , ret (rv "_ni") ]

def reheapDef : FunDef :=
  c.fnP "Reheap" [("row", c.eT)] (some (.scalar .u32)) [u32L "_old", u32L "_ni", arrL c "_a"]
    ([ when (lnot (rf "row" (inF c))) [call (c.fn "Insert") (c.args ++ [rv "row"]), ret (rf "row" (idxF c))] ]
     ++ reheapInSS c)

def reheapFirstDef : FunDef :=
  c.fnP "ReheapFirst" [] (some (.scalar .u32)) [u32L "_z", u32L "_ni", arrL c "_a", ptrL "_r" c.elem]
    [ when (eq (c.rpf "n") (u32l 0)) [ret (u32l 0)]
    , set (lv "_a") (c.rpf "elems"), set (lv "_r") (.rd (at_ "_a" "_z"))
    , callTo "_ni" (c.fn "Reheap") (c.args ++ [rv "_r"])
    , ret (rv "_ni") ]

/-- `void Set(row, new_key)`, `cond` the field's `inscond` on `row`. When
the condition fails, the old key is put back around `Remove` (which does not
read it), so that `Remove` runs on the heap as it was. -/
def setDef (kt : ScalarTy) (cond : Expr) : FunDef :=
  c.fnP "Set" [("row", c.eT), ("new_key", .scalar kt)] none [LocalDef.zeroed "_k" kt]
    [ set (lv "_k") (rf "row" key)
    , set (fx "row" key) (rv "new_key")
    , ifte cond [call (c.fn "Reheap") (c.args ++ [rv "row"])]
        [set (fx "row" key) (rv "_k"), call (c.fn "Remove") (c.args ++ [rv "row"]), set (fx "row" key) (rv "new_key")] ]

def setIfBetterDef (kt : ScalarTy) : FunDef :=
  c.fnP "SetIfBetter" [("row", c.eT), ("new_key", .scalar kt)] none [boolL "_b"]
    [ set (lv "_b") (bl true)
    , when (rf "row" (inF c)) [callTo "_b" (c.fn "ElemLtval") [rv "row", rv "new_key"], set (lv "_b") (lnot (rv "_b"))]
    , when (rv "_b") [call (c.fn "Set") (c.args ++ [rv "row", rv "new_key"])] ]

def deallocDef : FunDef :=
  c.fnP "Dealloc" [] none [arrL c "_a"]
    [ call (c.fn "RemoveAll") c.args
    , when (lt (u32l 0) (c.rpf "max")) [set (lv "_a") (c.rpf "elems"), .free "_a" (arrTy c)]
    , set (c.pf "max") (u32l 0)
    , set (c.pf "elems") (.null (arrTy c)) ]

/-- The functions this card adds, after `emit`'s. -/
def restFuns (kt : ScalarTy) (cond : Expr) : List FunDef :=
  [elemLtDef c key, elemLtvalDef c key kt, emptyQDef c, removeAllDef c, reheapDef c, reheapFirstDef c,
   setDef c key kt cond, setIfBetterDef c kt, deallocDef c]

/-- Every `Bheap` function: `emit`'s and this card's. -/
def emitAll (kt : ScalarTy) (cond : Expr) : Emit :=
  { emit c key with funs := (emit c key).funs ++ restFuns c key kt cond }

end Amcc.Gen.Bheap
