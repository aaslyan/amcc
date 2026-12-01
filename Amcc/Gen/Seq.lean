import Amcc.Gen.Basic

/-!
# `Tary`, `Bheap`, `Inlary` of a ctype, and `Tpool`

* **`Tary`** (`cpp/amc/tary.cpp`): a heap array of elements, `<f>_elems`,
  with `<f>_n` used and `<f>_max` allocated. `Alloc` appends a cleared
  element (growing first), `AbsReserve(n)` grows to `max(2·max, n, 4)` by
  allocate, copy, free — `amc` reallocates, which the subset does not have;
  the effect on the elements is the same — and a refused allocation traps
  (`amc`: `FatalErrorExit("tary_nomem")`). `qFind(i)` is the unchecked
  `&elems[i]`, `Find(i)` the checked one, `RemoveAll` empties it, `N` counts.
  Growth moves the elements, as `amc`'s does: a pointer into a `Tary` does
  not survive an `Alloc`.
* **`Bheap`** (`cpp/amc/bheap.cpp`): a heap array of element pointers ordered
  by `dmmeta.sortfld`, each element holding its index `$xfname_idx`.
  `Upheap`/`Downheap` return the new index without storing the row, as
  `amc`'s do; `Insert`, `Remove`, `RemoveFirst`, `First`, `InBheapQ`, `N`,
  `Reserve`. `amc`'s `Compact` (shrinking after removals) is not generated.
* **`Ptr`**: a plain pointer to one row, stored in the field itself
  (`Dmmeta.fieldTy`): `Get` and `Set`, no xref and no ownership. `amc` emits
  no functions for a `Ptr` (it is a public member); the round asks for the
  two accessors.
* **`Inlary` of a ctype**: the array is inline in the owner (`Dmmeta.fieldTy`);
  `Find(i)` returns `&a[i]` or `NULL` past the bound, `qFind(i)` is
  unchecked, `N` is the bound.
* **`Tpool`** (`cpp/amc/tpool.cpp`): a free list of rows over the allocator
  oracle. `AllocMaybe` pops a row off the free list and clears it, or asks
  the allocator for a new one, or returns `NULL` when it refuses; `Alloc`
  traps instead (`amc`'s `Alloc` exits); `Delete` takes the row out of every
  index (`Unxref`) and pushes it on the free list; `Reserve(n)` puts up to
  `n` new rows on the free list and says how many. `amc` carves its rows
  from chunks it reserves itself; here each row is its own block from the
  allocator, which is where `Valloc`'s pools come in. The free link is a
  field `$xfname_next` on the element (`amc` overlays it on the row).
-/

namespace Amcc.Gen

open CSubset

/-- The trap a refused allocation stops with (`amc`'s `FatalErrorExit`). -/
def trapNoMem : Nat := 5

namespace Tary

variable (c : FieldCtx) (structs : List StructDef)

def arrTy : Ty := .arr (.strct c.elem) heapBound
def arrL (x : Ident) : LocalDef := { name := x, ty := .ptr (arrTy c), init := .null (arrTy c) }
def at_ (a i : Ident) : LVal := .idx (.deref a) (.var i)

def absReserveDef : FunDef :=
  c.fnP "AbsReserve" [("n", .scalar .u32)] none [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", arrL c "_ob", arrL c "_nb"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nm") (add (rv "_old") (rv "_old"))
      , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
      , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
      , .alloc "_nb" (arrTy c) (some (.var "_nm"))
      , when (eq (rv "_nb") (.null (arrTy c))) [.trap trapNoMem]
      , set (lv "_ob") (c.rpf "elems")
      , set (lv "_cnt") (c.rpf "n")
      , .forN "_i" (.var "_cnt") (blk (copyAt structs (at_ "_nb" "_i") (at_ "_ob" "_i") (.strct c.elem)))
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "elems") (rv "_nb")
      , set (c.pf "max") (rv "_nm") ] ]

def reserveDef : FunDef :=
  c.fnP "Reserve" [("n", .scalar .u32)] none []
    [when (lt (c.rpf "max") (add (c.rpf "n") (rv "n")))
      [call (c.fn "AbsReserve") (c.args ++ [add (c.rpf "n") (rv "n")])]]

/-- `AbsReserveMaybe(n)`: `AbsReserve(n)` that answers instead of stopping.
With `n ≤ max` it answers true and changes nothing; else it asks the
allocator for `max(2·max, n, 4)` elements, and if it is refused it answers
false having changed nothing; else it does what `AbsReserve` does and answers
true.  (`AbsReserve` traps when refused: a caller that must not stop for
want of memory -- one that refuses its input instead -- has no other way to
make room for an array.) -/
def absReserveMaybeDef : FunDef :=
  c.fnP "AbsReserveMaybe" [("n", .scalar .u32)] (some (.scalar .bool))
    [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", arrL c "_ob", arrL c "_nb"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nm") (add (rv "_old") (rv "_old"))
      , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
      , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
      , .alloc "_nb" (arrTy c) (some (.var "_nm"))
      , when (eq (rv "_nb") (.null (arrTy c))) [ret (bl false)]
      , set (lv "_ob") (c.rpf "elems")
      , set (lv "_cnt") (c.rpf "n")
      , .forN "_i" (.var "_cnt") (blk (copyAt structs (at_ "_nb" "_i") (at_ "_ob" "_i") (.strct c.elem)))
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "elems") (rv "_nb")
      , set (c.pf "max") (rv "_nm") ]
    , ret (bl true) ]

def allocDef : FunDef :=
  c.fnP "Alloc" [] (some c.eT) [u32L "_i", arrL c "_a"]
    ([ when (le (c.rpf "max") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
     , set (lv "_i") (c.rpf "n")
     , set (lv "_a") (c.rpf "elems") ]
     ++ zeroAt structs (at_ "_a" "_i") (.strct c.elem)
     ++ [ set (c.pf "n") (add (rv "_i") (u32l 1))
        , ret (.addr (at_ "_a" "_i")) ])

def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]

def qFindDef : FunDef :=
  c.fnP "qFind" [("i", .scalar .u32)] (some c.eT) [u32L "_i", arrL c "_a"]
    [set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.addr (at_ "_a" "_i"))]

def findDef : FunDef :=
  c.fnP "Find" [("i", .scalar .u32)] (some c.eT) [u32L "_i", arrL c "_a"]
    [ when (le (c.rpf "n") (rv "i")) [ret c.enul]
    , set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.addr (at_ "_a" "_i")) ]

def removeAllDef : FunDef := c.fnP "RemoveAll" [] none [] [set (c.pf "n") (u32l 0)]

/-- `Release()`: free the backing array block if allocated (`max > 0`), and reset
`elems = NULL`, `n = 0`, `max = 0`. A no-op when unallocated (`max == 0`). -/
def releaseDef : FunDef :=
  c.fnP "Release" [] none [u32L "_old", arrL c "_ob"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (c.rpf "elems")
      , .free "_ob" (arrTy c)
      , set (c.pf "elems") (.null (arrTy c))
      , set (c.pf "n") (u32l 0)
      , set (c.pf "max") (u32l 0) ] ]

/-! ### The rest of `Tary` (card `tary-rest`)

Readers, removal, bulk and positional allocation, and the copy from
another owner, each built on the functions above: `AllocN` is `Reserve`
then `Alloc` per element (each has room), `AllocNAt` is `AllocN` then a
backward shift and the clearing of the gap, `AllocAt` is `AllocNAt(1, at)`,
`Setary` is `RemoveAll`, `Reserve` and `Alloc` with a copy per element.
`amc`'s `aryptr` results are the first inserted element's pointer
(`Find`: `NULL` when nothing is inserted at the end). -/

/-- The trap a position past the end stops with (`amc`'s
`FatalErrorExit("bad_alloc_at")`). -/
def trapBadIndex : Nat := 6

def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "n") (u32l 0))]

def maxDef : FunDef := c.fnP "Max" [] (some (.scalar .u32)) [] [ret (c.rpf "max")]

def lastDef : FunDef :=
  c.fnP "Last" [] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "Find") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")]

def qLastDef : FunDef :=
  c.fnP "qLast" [] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")]

def removeLastDef : FunDef :=
  c.fnP "RemoveLast" [] none [] [when (lt (u32l 0) (c.rpf "n")) [set (c.pf "n") (sub (c.rpf "n") (u32l 1))]]

/-- `Remove(i)`'s loop body: element `i + _t + 1` down to `i + _t`. -/
def removeBody : List Stmt :=
  [set (lv "_d") (add (rv "i") (rv "_t")), set (lv "_s") (add (rv "_d") (u32l 1))]
    ++ copyAt structs (at_ "_a" "_d") (at_ "_a" "_s") (.strct c.elem)

def removeDef : FunDef :=
  c.fnP "Remove" [("i", .scalar .u32)] none
    [u32L "_n", u32L "_k", u32L "_t", u32L "_d", u32L "_s", arrL c "_a"]
    [ set (lv "_n") (c.rpf "n")
    , when (lt (rv "i") (rv "_n"))
      [ set (lv "_a") (c.rpf "elems")
      , set (lv "_k") (sub (sub (rv "_n") (rv "i")) (u32l 1))
      , .forN "_t" (.var "_k") (blk (removeBody c structs))
      , set (c.pf "n") (sub (rv "_n") (u32l 1)) ] ]

def allocNDef : FunDef :=
  c.fnP "AllocN" [("n_elems", .scalar .u32)] (some c.eT) [u32L "_old", u32L "_i", ptrL "_r" c.elem]
    [ call (c.fn "Reserve") (c.args ++ [rv "n_elems"])
    , set (lv "_old") (c.rpf "n")
    , .forN "_i" (.var "n_elems") (blk [callTo "_r" (c.fn "Alloc") c.args])
    , callTo "_r" (c.fn "Find") (c.args ++ [rv "_old"])
    , ret (rv "_r") ]

/-- `AllocNVal`'s loop body: a new element, then `*val` copied into it. -/
def allocNValBody : List Stmt :=
  [callTo "_r" (c.fn "Alloc") c.args] ++ copyAt structs (.deref "_r") (.deref "val") (.strct c.elem)

def allocNValDef : FunDef :=
  c.fnP "AllocNVal" [("n_elems", .scalar .u32), ("val", c.eT)] (some c.eT)
    [u32L "_old", u32L "_i", ptrL "_r" c.elem]
    [ call (c.fn "Reserve") (c.args ++ [rv "n_elems"])
    , set (lv "_old") (c.rpf "n")
    , .forN "_i" (.var "n_elems") (blk (allocNValBody c structs))
    , callTo "_r" (c.fn "Find") (c.args ++ [rv "_old"])
    , ret (rv "_r") ]

/-- `AllocNAt`'s shift body: element `_n - _t - 1` up to `_n - _t - 1 + n_elems`. -/
def shiftBody : List Stmt :=
  [set (lv "_s") (sub (sub (rv "_n") (rv "_t")) (u32l 1)), set (lv "_d") (add (rv "_s") (rv "n_elems"))]
    ++ copyAt structs (at_ "_a" "_d") (at_ "_a" "_s") (.strct c.elem)

/-- `AllocNAt`'s clearing body: element `at + _t`. -/
def clearBody : List Stmt :=
  [set (lv "_d") (add (rv "at") (rv "_t"))] ++ zeroAt structs (at_ "_a" "_d") (.strct c.elem)

def allocNAtDef : FunDef :=
  c.fnP "AllocNAt" [("n_elems", .scalar .u32), ("at", .scalar .u32)] (some c.eT)
    [u32L "_n", u32L "_cnt", u32L "_t", u32L "_s", u32L "_d", ptrL "_r" c.elem, arrL c "_a"]
    [ set (lv "_n") (c.rpf "n")
    , when (lt (rv "_n") (rv "at")) [.trap trapBadIndex]
    , callTo "_r" (c.fn "AllocN") (c.args ++ [rv "n_elems"])
    , when (lt (u32l 0) (rv "n_elems"))
      [ set (lv "_a") (c.rpf "elems")
      , set (lv "_cnt") (sub (rv "_n") (rv "at"))
      , .forN "_t" (.var "_cnt") (blk (shiftBody c structs))
      , .forN "_t" (.var "n_elems") (blk (clearBody c structs)) ]
    , callTo "_r" (c.fn "Find") (c.args ++ [rv "at"])
    , ret (rv "_r") ]

def allocAtDef : FunDef :=
  c.fnP "AllocAt" [("at", .scalar .u32)] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "AllocNAt") (c.args ++ [u32l 1, rv "at"]), ret (rv "_r")]

/-- `Setary`'s loop body: a new element, then `rhs`'s element `_i` copied into it. -/
def setaryBody : List Stmt :=
  [callTo "_r" (c.fn "Alloc") c.args] ++ copyAt structs (.deref "_r") (at_ "_rb" "_i") (.strct c.elem)

/-- `Setary(rhs)`, for a row-owned field (`amc` emits none under the root). -/
def setaryDef : FunDef :=
  c.fnP "Setary" [("rhs", ptrT c.owner)] none [u32L "_k", u32L "_i", ptrL "_r" c.elem, arrL c "_rb"]
    [ call (c.fn "RemoveAll") c.args
    , set (lv "_k") (rf "rhs" (c.pfN "n"))
    , call (c.fn "Reserve") (c.args ++ [rv "_k"])
    , set (lv "_rb") (rf "rhs" (c.pfN "elems"))
    , .forN "_i" (.var "_k") (blk (setaryBody c structs)) ]

/-- The functions of card `tary-rest`. -/
def restFuns : List FunDef :=
  [emptyQDef c, maxDef c, lastDef c, qLastDef c, removeLastDef c, removeDef c structs, allocNDef c,
   allocNValDef c structs, allocNAtDef c structs, allocAtDef c]
  ++ (if c.glob.isNone then [setaryDef c structs] else [])

/-! ### Element spans (card `tier3-last`)

`amc`'s `algo::aryptr<E>` is a pointer and a count. Here it is the two
values: a pointer to an element array (`E (*)[…]`, the type of `elems`) and a
`u32` count. CSubset has no pointer arithmetic, so such a pointer is always
to the start of an array: what `Getary` returns (another owner's `elems`).
`Addary` is `AllocN` then a copy of the source's rows into the new ones,
`Insary` is `AllocNAt` then the same copy, `Setary2` is `RemoveAll` then
`Addary`. A non-empty source that is this array's own block traps
(`trapAlias`, `amc`'s `tary_alias`). -/

/-- The trap an aliasing copy stops with (`amc`'s `FatalErrorExit("tary_alias")`). -/
def trapAlias : Nat := 8

/-- The source type: a pointer to an element array. -/
def spanT : ValTy := .ptr (arrTy c)

/-- `Getary()`: the array, as `elems` (`NULL` before the first growth); its
count is `N()`. -/
def getaryDef : FunDef := c.fnP "Getary" [] (some (spanT c)) [] [ret (c.rpf "elems")]

/-- A non-empty source that is this array's block traps. -/
def aliasChk : Stmt :=
  when (lt (u32l 0) (rv "n_elems")) [when (eq (rv "rhs") (c.rpf "elems")) [.trap trapAlias]]

/-- The copy loop's body: `rhs`'s element `_t` into element `_at + _t`. -/
def fillBody : List Stmt :=
  [set (lv "_d") (add (rv "_at") (rv "_t"))] ++ copyAt structs (at_ "_a" "_d") (at_ "rhs" "_t") (.strct c.elem)

def spanLs : List LocalDef := [u32L "_at", u32L "_t", u32L "_d", ptrL "_r" c.elem, arrL c "_a"]
def insaryLs : List LocalDef := [u32L "_at", u32L "_t", u32L "_d", arrL c "_a"]

/-- `Addary(rhs, n_elems)`: the first inserted element (`NULL` when none). -/
def addaryDef : FunDef :=
  c.fnP "Addary" [("rhs", spanT c), ("n_elems", .scalar .u32)] (some c.eT) (spanLs c)
    [ aliasChk c
    , set (lv "_at") (c.rpf "n")
    , callTo "_r" (c.fn "AllocN") (c.args ++ [rv "n_elems"])
    , set (lv "_a") (c.rpf "elems")
    , .forN "_t" (.var "n_elems") (blk (fillBody c structs))
    , ret (rv "_r") ]

/-- `Insary(rhs, n_elems, at)`: trap 6 when `at > n`, as `AllocNAt`. -/
def insaryDef : FunDef :=
  c.fnP "Insary" [("rhs", spanT c), ("n_elems", .scalar .u32), ("at", .scalar .u32)] none (insaryLs c)
    [ aliasChk c
    , set (lv "_at") (rv "at")
    , call (c.fn "AllocNAt") (c.args ++ [rv "n_elems", rv "at"])
    , set (lv "_a") (c.rpf "elems")
    , .forN "_t" (.var "n_elems") (blk (fillBody c structs)) ]

/-- `Setary2(rhs, n_elems)` (`amc`'s `Setary(const aryptr &)`), row-owned only, as `amc`. -/
def setary2Def : FunDef :=
  c.fnP "Setary2" [("rhs", spanT c), ("n_elems", .scalar .u32)] none []
    [ call (c.fn "RemoveAll") c.args
    , call (c.fn "Addary") (c.args ++ [rv "rhs", rv "n_elems"]) ]

def spanFuns : List FunDef :=
  [getaryDef c, addaryDef c structs, insaryDef c structs]
  ++ (if c.glob.isNone then [setary2Def c] else [])

def emit : Emit where
  ownerFields := [(c.pfN "elems", .ptr (arrTy c)), (c.pfN "n", .scalar .u32), (c.pfN "max", .scalar .u32)]
  funs := [absReserveDef c structs, reserveDef c, absReserveMaybeDef c structs, allocDef c structs, nDef c,
           qFindDef c, findDef c, removeAllDef c, releaseDef c] ++ restFuns c structs
           ++ spanFuns c structs   -- card `tier3-last`

end Tary

namespace Bheap

variable (c : FieldCtx) (key : Ident)

def idxF := c.xfN "idx"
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

/-- `AbsReserveMaybe(n)`: non-trapping absolute reserve for `n` total heap
entries. With `n ≤ max` it answers `true` and changes nothing; else it asks the
allocator for `max(2·max, n, 4)` pointers, and if refused it answers `false`
having changed nothing; else it copies the active pointers, frees the old array,
updates the owner, and answers `true`. -/
def absReserveMaybeDef : FunDef :=
  c.fnP "AbsReserveMaybe" [("n", .scalar .u32)] (some (.scalar .bool))
    [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", arrL c "_ob", arrL c "_nb"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nm") (add (rv "_old") (rv "_old"))
      , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
      , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
      , .alloc "_nb" (arrTy c) (some (.var "_nm"))
      , when (eq (rv "_nb") (.null (arrTy c))) [ret (bl false)]
      , set (lv "_ob") (c.rpf "elems")
      , set (lv "_cnt") (c.rpf "n")
      , .forN "_i" (.var "_cnt") (set (at_ "_nb" "_i") (.rd (at_ "_ob" "_i")))
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "elems") (rv "_nb")
      , set (c.pf "max") (rv "_nm") ]
    , ret (bl true) ]

/-- `Release()`: precondition the heap is empty (`n == 0`); frees the backing
pointer array if allocated (`max > 0`) and resets `elems = NULL`, `max = 0`.
A no-op when unallocated (`max == 0`). -/
def releaseDef : FunDef :=
  c.fnP "Release" [] none [u32L "_old", arrL c "_ob"]
    [ set (lv "_old") (c.rpf "max")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (c.rpf "elems")
      , .free "_ob" (arrTy c)
      , set (c.pf "elems") (.null (arrTy c))
      , set (c.pf "max") (u32l 0) ] ]

/-- `uint32_t Upheap(row, idx)` -/
def upheapDef : FunDef :=
  c.fnP "Upheap" [("row", c.eT), ("idx", .scalar .u32)] (some (.scalar .u32))
    [u32L "_i", u32L "_j", u32L "_it", boolL "_stop", arrL c "_a", ptrL "_p" c.elem]
    [ set (lv "_i") (rv "idx"), set (lv "_a") (c.rpf "elems")
    , loopW "_it" maxIt (land (lt (u32l 0) (rv "_i")) (lnot (rv "_stop")))
      [ set (lv "_j") (.bin .shr (sub (rv "_i") (u32l 1)) (u32l 1))
      , set (lv "_p") (.rd (at_ "_a" "_j"))
      , ifte (lt (rf "row" key) (rf "_p" key))
        [ set (fx "_p" (idxF c)) (rv "_i"), set (at_ "_a" "_i") (rv "_p"), set (lv "_i") (rv "_j") ]
        [ set (lv "_stop") (bl true) ] ]
    , ret (rv "_i") ]

/-- `uint32_t Downheap(row, idx)` -/
def downheapDef : FunDef :=
  c.fnP "Downheap" [("row", c.eT), ("idx", .scalar .u32)] (some (.scalar .u32))
    [u32L "_i", u32L "_ch", u32L "_rc", u32L "_n", u32L "_it", boolL "_stop", arrL c "_a",
     ptrL "_p" c.elem, ptrL "_q" c.elem]
    [ set (lv "_i") (rv "idx"), set (lv "_a") (c.rpf "elems"), set (lv "_n") (c.rpf "n")
    , set (lv "_ch") (add (add (rv "_i") (rv "_i")) (u32l 1))
    , loopW "_it" maxIt (land (lt (rv "_ch") (rv "_n")) (lnot (rv "_stop")))
      [ set (lv "_p") (.rd (at_ "_a" "_ch"))
      , set (lv "_rc") (add (rv "_ch") (u32l 1))
      , when (lt (rv "_rc") (rv "_n"))
        [ set (lv "_q") (.rd (at_ "_a" "_rc"))
        , when (lt (rf "_q" key) (rf "_p" key)) [set (lv "_ch") (rv "_rc"), set (lv "_p") (rv "_q")] ]
      , ifte (lt (rf "_p" key) (rf "row" key))
        [ set (fx "_p" (idxF c)) (rv "_i"), set (at_ "_a" "_i") (rv "_p"), set (lv "_i") (rv "_ch")
        , set (lv "_ch") (add (add (rv "_i") (rv "_i")) (u32l 1)) ]
        [ set (lv "_stop") (bl true) ] ]
    , ret (rv "_i") ]

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none [u32L "_n", u32L "_ni", arrL c "_a"]
    [ when (lnot (rf "row" (inF c)))
      [ when (le (c.rpf "max") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
      , set (lv "_n") (c.rpf "n")
      , set (c.pf "n") (add (rv "_n") (u32l 1))
      , callTo "_ni" (c.fn "Upheap") (c.args ++ [rv "row", rv "_n"])
      , set (fx "row" (idxF c)) (rv "_ni"), set (fx "row" (inF c)) (bl true)
      , set (lv "_a") (c.rpf "elems")
      , set (at_ "_a" "_ni") (rv "row") ] ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none [u32L "_old", u32L "_n", u32L "_ni", arrL c "_a", ptrL "_e" c.elem]
    [ when (rf "row" (inF c))
      [ set (lv "_old") (rf "row" (idxF c))
      , set (fx "row" (inF c)) (bl false)
      , set (lv "_n") (sub (c.rpf "n") (u32l 1))
      , set (c.pf "n") (rv "_n")
      , when (ne (rv "_old") (rv "_n"))
        [ set (lv "_a") (c.rpf "elems")
        , set (lv "_e") (.rd (at_ "_a" "_n"))
        , callTo "_ni" (c.fn "Upheap") (c.args ++ [rv "_e", rv "_old"])
        , when (eq (rv "_ni") (rv "_old")) [callTo "_ni" (c.fn "Downheap") (c.args ++ [rv "_e", rv "_old"])]
        , set (fx "_e" (idxF c)) (rv "_ni")
        , set (at_ "_a" "_ni") (rv "_e") ] ] ]

def firstDef : FunDef :=
  c.fnP "First" [] (some c.eT) [u32L "_z", arrL c "_a"]
    [ when (eq (c.rpf "n") (u32l 0)) [ret c.enul]
    , set (lv "_a") (c.rpf "elems"), ret (.rd (at_ "_a" "_z")) ]

def removeFirstDef : FunDef :=
  c.fnP "RemoveFirst" [] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "First") c.args
    , when (notNull "_r" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_r"])]
    , ret (rv "_r") ]

def inQDef : FunDef := c.fnR "InBheapQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (inF c))]
def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]

def emit : Emit where
  ownerFields := [(c.pfN "elems", .ptr (arrTy c)), (c.pfN "n", .scalar .u32), (c.pfN "max", .scalar .u32)]
  elemFields := [(idxF c, .scalar .u32), (inF c, .scalar .bool)]
  funs := [reserveDef c, absReserveMaybeDef c, releaseDef c, upheapDef c key, downheapDef c key, insertDef c, removeDef c, firstDef c,
           removeFirstDef c, inQDef c, nDef c]

end Bheap

namespace Inlary

variable (c : FieldCtx) (bound : Nat)

/-- The array itself, on the owner: `parent->group`. -/
def arr : LVal := fx "parent" c.fld

def findDef : FunDef :=
  c.fnP "Find" [("i", .scalar .u64)] (some c.eT) [u32L "_i"]
    [ when (le (u64l bound) (rv "i")) [ret c.enul]
    , set (lv "_i") (.cast .u32 (rv "i"))
    , ret (.addr (.idx (arr c) (.var "_i"))) ]

def qFindDef : FunDef :=
  c.fnP "qFind" [("i", .scalar .u32)] (some c.eT) [u32L "_i"]
    [set (lv "_i") (rv "i"), ret (.addr (.idx (arr c) (.var "_i")))]

/-- `uint32_t N()`: the bound, which no parent changes — so `N` takes none. -/
def nDef : FunDef := c.fnR "N" [] (some (.scalar .u32)) [] [ret (u32l bound)]

def emit : Emit where
  funs := [findDef c bound, qFindDef c, nDef c bound]

end Inlary

namespace Ptr

variable (c : FieldCtx)

/-- The pointer itself, on its row: `parent->f`. -/
def slot : LVal := fx "parent" c.fld

/-- `E *Get()` -/
def getDef : FunDef := c.fnP "Get" [] (some c.eT) [] [ret (.rd (slot c))]

/-- `void Set(E *v)` -/
def setDef : FunDef := c.fnP "Set" [("v", c.eT)] none [] [set (slot c) (rv "v")]

def emit : Emit where
  funs := [getDef c, setDef c]

/-! card `tier3-small`: a `Ptr` under an xref is a one-row index. The row
keeps a flag `$xfname_in` (`amc`: none; `Remove` compares the pointer), which
`Unxref` tests as it does every index's. -/

/-- The row's membership flag. -/
def inF : Ident := c.xfN "in"

/-- `bool InsertMaybe(E *row)`: when the field is `NULL` or `row`, it becomes
`row` and the row's flag is set; the answer says whether. -/
def insertMaybeDef : FunDef :=
  c.fnP "InsertMaybe" [("row", c.eT)] (some (.scalar .bool)) [ptrL "_r" c.elem, boolL "_ok"]
    [ set (lv "_r") (.rd (slot c))
    , set (lv "_ok") (lor (isNull "_r" c.elem) (eq (rv "_r") (rv "row")))
    , when (rv "_ok") [set (slot c) (rv "row"), set (fx "row" (inF c)) (bl true)]
    , ret (rv "_ok") ]

/-- `void Remove(E *row)`: when the field is `row`, it becomes `NULL` and the
row's flag is cleared. -/
def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none [ptrL "_r" c.elem]
    [ set (lv "_r") (.rd (slot c))
    , when (eq (rv "_r") (rv "row")) [set (slot c) c.enul, set (fx "row" (inF c)) (bl false)] ]

/-- A `Ptr` under an xref: the accessors, and the index's two functions. -/
def emitX : Emit where
  elemFields := [(inF c, .scalar .bool)]
  funs := [getDef c, setDef c, insertMaybeDef c, removeDef c]

end Ptr

namespace Tpool

variable (c : FieldCtx) (structs : List StructDef)

/-- The free list's head on the owner, and its link on the element. -/
def freeF := c.pfN "free"
def nextF := c.xfN "next"

/-- `E *AllocMaybe()`: a row off the free list, cleared, else a new one from
the allocator, else `NULL`. -/
def allocMaybeDef : FunDef :=
  c.fnP "AllocMaybe" [] (some c.eT) [ptrL "_r" c.elem]
    [ set (lv "_r") (c.rpf "free")
    , ifte (notNull "_r" c.elem)
      ([ set (c.pf "free") (rf "_r" (nextF c)) ] ++ zeroAt structs (.deref "_r") (.strct c.elem))
      [ .alloc "_r" (.strct c.elem) none ]
    , ret (rv "_r") ]

/-- `E *Alloc()`: `AllocMaybe`, trapping on a refusal (`amc`'s `Alloc` exits). -/
def allocDef : FunDef :=
  c.fnP "Alloc" [] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "AllocMaybe") c.args
    , when (isNull "_r" c.elem) [.trap trapNoMem]
    , ret (rv "_r") ]

/-- `Delete(row)`: out of every index (`Unxref`, when the element has xrefs),
then back on the free list. -/
def deleteDef (unxref : Option Ident) : FunDef :=
  c.fnP "Delete" [("row", c.eT)] none []
    ((match unxref with | some u => [call u [rv "row"]] | none => [])
     ++ [ set (fx "row" (nextF c)) (c.rpf "free"), set (c.pf "free") (rv "row") ])

/-- `uint32_t Reserve(n)`: put up to `n` new rows on the free list; how many. -/
def reserveDef : FunDef :=
  c.fnP "Reserve" [("n", .scalar .u32)] (some (.scalar .u32)) [ptrL "_r" c.elem, u32L "_i", u32L "_k", boolL "_stop"]
    [ loopW "_i" (.var "n") (lnot (rv "_stop"))
      [ .alloc "_r" (.strct c.elem) none
      , ifte (isNull "_r" c.elem) [set (lv "_stop") (bl true)]
          [ set (fx "_r" (nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r")
          , set (lv "_k") (add (rv "_k") (u32l 1)) ] ]
    , ret (rv "_k") ]

def emit (unxref : Option Ident) : Emit where
  ownerFields := [(freeF c, .ptr (.strct c.elem))]
  elemFields := [(nextF c, .ptr (.strct c.elem))]
  funs := [allocMaybeDef c structs, allocDef c, deleteDef c unxref, reserveDef c]

end Tpool

end Amcc.Gen
