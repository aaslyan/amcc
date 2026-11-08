import Amcc.Gen.Ptrary
import Amcc.Gen.Ccmp

/-!
# Sorting a `Ptrary` by a field of its rows (card `t5c`)

A `dmmeta.fsort` record on an array field (`cpp/amc/sort.cpp`) names a
scalar field `k` of the element, the **sort field**, and a sort type. On a
`Ptrary` (an array of row pointers) AMCC generates:

* `bool Lt(elem_a, elem_b)`: `elem_a->k < elem_b->k` (as numbers, through
  `u64`).
* `void Swap(parent, i, j)`: `elems[i]` and `elems[j]` exchanged;
  `void Rotleft(parent, i, j, k)`: `elems[i], elems[j], elems[k]` take
  `elems[j], elems[k], elems[i]`. `amc` passes the two (three) elements by
  C++ reference; CSubset has no references, so the helpers take indices.
* `bool SortedQ(parent)`: no element's key is below the one before it.
* `void InsertionSort(parent)` and `void IntInsertionSort(elems, n)`: the
  insertion sort, by adjacent exchanges — element `i` is moved down while
  its key is below the one before it (`amc` shifts, then stores once; the
  array each produces is the same: the stable sort).
* `void HeapSort(parent)`, `void QuickSort(parent)`: **the same insertion
  sort** (`docs/DIVERGENCE.md` §4.30): the same result, quadratic time.
  `amc`'s heap sort and introspective quick sort (`IntHeapSort`,
  `IntQuickSort`) are not generated.

As in `amc`, sort type `InsertionSort` gives `InsertionSort`, `HeapSort`
gives `HeapSort`, `QuickSort` gives all three; `IntInsertionSort` comes with
`InsertionSort`.
-/

namespace Amcc.Gen.Sort

open CSubset Amcc.Gen

/-- One sorted `Ptrary`: the field, the sort field, the sort type. -/
structure St where
  c : FieldCtx
  key : Ident
  kt : ScalarTy
  sorttype : String
  deriving Repr, Inhabited, DecidableEq

variable (s : St)

def needIns : Bool := s.sorttype == "InsertionSort" || s.sorttype == "QuickSort"
def needHeap : Bool := s.sorttype == "HeapSort" || s.sorttype == "QuickSort"
def needQuick : Bool := s.sorttype == "QuickSort"

/-- `(u64)x->k`. -/
def kv (x : Ident) : Expr := Ccmp.fv x s.key

def at_ := Ptrary.at_

def ltDef : FunDef :=
  s.c.fnR "Lt" [("elem_a", s.c.eT), ("elem_b", s.c.eT)] (some (.scalar .bool)) []
    [ret (lt (kv s "elem_a") (kv s "elem_b"))]

def swapDef : FunDef :=
  s.c.fnP "Swap" [("i", .scalar .u32), ("j", .scalar .u32)] none [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem]
    [ set (lv "_a") (s.c.rpf "elems"), set (lv "_t") (.rd (at_ "_a" "i"))
    , set (at_ "_a" "i") (.rd (at_ "_a" "j")), set (at_ "_a" "j") (rv "_t") ]

def rotleftDef : FunDef :=
  s.c.fnP "Rotleft" [("i", .scalar .u32), ("j", .scalar .u32), ("k", .scalar .u32)] none
    [Ptrary.arrL s.c "_a", ptrL "_t" s.c.elem]
    [ set (lv "_a") (s.c.rpf "elems"), set (lv "_t") (.rd (at_ "_a" "i"))
    , set (at_ "_a" "i") (.rd (at_ "_a" "j")), set (at_ "_a" "j") (.rd (at_ "_a" "k"))
    , set (at_ "_a" "k") (rv "_t") ]

/-- One check of `SortedQ`: element `_i` (past the first) against the one before. -/
def sortedBody : List Stmt :=
  [ when (lt (u32l 0) (rv "_i"))
      [ set (lv "_j") (sub (rv "_i") (u32l 1)), set (lv "_x") (.rd (at_ "_a" "_i"))
      , set (lv "_y") (.rd (at_ "_a" "_j")), when (lt (kv s "_x") (kv s "_y")) [set (lv "_ok") (bl false)] ] ]

def sortedQDef : FunDef :=
  s.c.fnP "SortedQ" [] (some (.scalar .bool))
    [u32L "_n", Ptrary.arrL s.c "_a", u32L "_i", u32L "_j", ptrL "_x" s.c.elem, ptrL "_y" s.c.elem, boolL "_ok"]
    [ set (lv "_n") (s.c.rpf "n"), set (lv "_a") (s.c.rpf "elems"), set (lv "_ok") (bl true)
    , .forN "_i" (.var "_n") (blk (sortedBody s)), ret (rv "_ok") ]

/-- One exchange of the insertion: `_x` (at `_j`) below `_y` (at `_j1`) goes down. -/
def siftBody : List Stmt :=
  [ set (lv "_x") (.rd (at_ "_a" "_j")), set (lv "_y") (.rd (at_ "_a" "_j1"))
  , ifte (lt (kv s "_x") (kv s "_y"))
      [ set (at_ "_a" "_j1") (rv "_x"), set (at_ "_a" "_j") (rv "_y")
      , set (lv "_j") (rv "_j1"), set (lv "_j1") (sub (rv "_j1") (u32l 1)) ]
      [ set (lv "_go") (bl false) ] ]

/-- Element `_i` moved down while it is below the one before: at most `_i`
exchanges. -/
def outerBody : List Stmt :=
  [ set (lv "_j") (rv "_i"), set (lv "_j1") (sub (rv "_i") (u32l 1)), set (lv "_go") (bl true)
  , .forW "_k" (.var "_i") (rv "_go") (blk (siftBody s)) ]

/-- The insertion sort of the `_n` elements at `_a`. -/
def sortSS : List Stmt := [.forN "_i" (.var "_n") (blk (outerBody s))]

def sortLs : List LocalDef :=
  [ u32L "_n", Ptrary.arrL s.c "_a", u32L "_i", u32L "_j", u32L "_j1", u32L "_k", boolL "_go"
  , ptrL "_x" s.c.elem, ptrL "_y" s.c.elem ]

/-- A sort of the field: the insertion sort of `parent`'s array. -/
def sortDef (op : String) : FunDef :=
  s.c.fnP op [] none (sortLs s) ([set (lv "_n") (s.c.rpf "n"), set (lv "_a") (s.c.rpf "elems")] ++ sortSS s)

/-- `IntInsertionSort(elems, n)`: the insertion sort of `n` elements at `elems`. -/
def intInsertionSortDef : FunDef :=
  s.c.fnR "IntInsertionSort" [("elems", .ptr (Ptrary.arrTy s.c)), ("n", .scalar .u32)] none (sortLs s)
    ([set (lv "_n") (rv "n"), set (lv "_a") (rv "elems")] ++ sortSS s)

def funs : List FunDef :=
  [swapDef s, rotleftDef s, ltDef s, sortedQDef s]
  ++ (if needIns s then [intInsertionSortDef s] else [])
  ++ (if needIns s then [sortDef s "InsertionSort"] else [])
  ++ (if needHeap s then [sortDef s "HeapSort"] else [])
  ++ (if needQuick s then [sortDef s "QuickSort"] else [])

end Amcc.Gen.Sort
