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
  c.fnP "Reserve" [("n", .scalar .u32)] none [] [call (c.fn "AbsReserve") (c.args ++ [add (c.rpf "n") (rv "n")])]

def allocDef : FunDef :=
  c.fnP "Alloc" [] (some c.eT) [u32L "_i", arrL c "_a"]
    ([ call (c.fn "Reserve") (c.args ++ [u32l 1])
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

def emit : Emit where
  ownerFields := [(c.pfN "elems", .ptr (arrTy c)), (c.pfN "n", .scalar .u32), (c.pfN "max", .scalar .u32)]
  funs := [absReserveDef c structs, reserveDef c, allocDef c structs, nDef c, qFindDef c, findDef c,
           removeAllDef c]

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
      [ call (c.fn "Reserve") (c.args ++ [u32l 1])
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
  funs := [reserveDef c, upheapDef c key, downheapDef c key, insertDef c, removeDef c, firstDef c,
           removeFirstDef c, inQDef c, nDef c]

end Bheap

namespace Inlary

variable (c : FieldCtx) (bound : Nat)

/-- The array itself, on the owner: `g_Root.group` or `parent->group`. -/
def arr : LVal := match c.glob with
  | some g => .fld (.glob g) c.fld
  | none   => fx "parent" c.fld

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

/-- The pointer itself, on its row: `g_Root.f` or `parent->f`. -/
def slot : LVal := match c.glob with
  | some g => .fld (.glob g) c.fld
  | none   => fx "parent" c.fld

/-- `E *Get()` -/
def getDef : FunDef := c.fnP "Get" [] (some c.eT) [] [ret (.rd (slot c))]

/-- `void Set(E *v)` -/
def setDef : FunDef := c.fnP "Set" [("v", c.eT)] none [] [set (slot c) (rv "v")]

def emit : Emit where
  funs := [getDef c, setDef c]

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
