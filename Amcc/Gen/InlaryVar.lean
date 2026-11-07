import Amcc.Gen.Seq
import Amcc.Gen.Lary

/-!
# `Inlary`: `Max`, and the counted form (card `inlary-rest`)

`amc`'s `Inlary` (`cpp/amc/inlary.cpp`) has two forms. With `min = max` it
is a fixed array of `max` elements (`Amcc/Gen/Seq.lean`: `Find`, `qFind`,
`N`); this file adds its `Max`. With `min < max` it is a **pool with a
count**: room for `max` elements inline in the owner (`E f[max]`, as the
fixed form) and `<f>_n`, the number in use, at the front.

* `N()` returns the count, `EmptyQ()` whether it is zero, `Max()` the room.
* `Find(i)` returns `&f[i]` for `i < n`, else `NULL`; `qFind(i)` is the
  fixed form's, unchecked.
* `AllocMem()` returns `&f[n]` and counts it, `NULL` when full;
  `AllocMaybe()` clears the element, `Alloc()` traps instead of `NULL`.
  Nothing is allocated: the room is the owner's.
* `RemoveLast()` drops the last element, calling `<E>_Unxref` on it first
  when `E` has xrefs (`amc`'s destructor); `RemoveAll()` sets `n = 0`, or
  with xrefs runs `RemoveLast` `n` times. These, `N`, `EmptyQ` and
  `AllocMaybe` are `Lary`'s functions (`Amcc/Gen/Lary.lean`): they read the
  owner's `<f>_n` and call `qFind`/`AllocMem` by name, and mean the same here.
* `rowid_Get(row)` is the index of the element `row`: CSubset has no pointer
  subtraction, so it compares `&f[_i]` with `row` for every `_i < max`
  (`docs/DIVERGENCE.md` §4.16).

`0 < min < max` (`amc`'s `Init` then preallocates `min` elements) is
rejected: AMCC's zero state is the empty array.
-/

namespace Amcc.Gen

open CSubset

namespace Inlary

/-- `some min` when the field's `dmmeta.inlary` record has `min < max`: the
counted form. -/
def counted? (d : Dmmeta.Db) (owner f : Ident) : Option Nat :=
  match d.attr? .inlary owner f with
  | some (.inlary mn mx) => if mn < mx then some mn else none
  | _ => none

variable (c : FieldCtx) (structs : List StructDef) (bound : Nat)

/-- `uint32_t Max()`: the room, a constant, so it takes no parent (as `N`). -/
def maxDef : FunDef := c.fnR "Max" [] (some (.scalar .u32)) [] [ret (u32l bound)]

/-- The count on the owner, `parent->f_n`. -/
def nF : Ident := c.pfN "n"

/-- `uint32_t N()`: the count. -/
def nVDef : FunDef := Lary.nDef c

/-- `bool EmptyQ()`: no element in use. -/
def emptyQDef : FunDef := Lary.emptyQDef c

/-- `E *Find(i)`: element `i` while `i < n`, else `NULL`. -/
def findVDef : FunDef :=
  c.fnP "Find" [("i", .scalar .u64)] (some c.eT) [u32L "_i"]
    [ when (le (.cast .u64 (c.rpf "n")) (rv "i")) [ret c.enul]
    , set (lv "_i") (.cast .u32 (rv "i"))
    , ret (.addr (.idx (arr c) (.var "_i"))) ]

/-- `E *AllocMem()`: the next element, counted; `NULL` when full. The
element is not cleared. -/
def allocMemDef : FunDef :=
  c.fnP "AllocMem" [] (some c.eT) [u32L "_i"]
    [ set (lv "_i") (c.rpf "n")
    , when (le (u32l bound) (rv "_i")) [ret c.enul]
    , set (c.pf "n") (add (rv "_i") (u32l 1))
    , ret (.addr (.idx (arr c) (.var "_i"))) ]

/-- `E *AllocMaybe()`: `AllocMem`, the element cleared. -/
def allocMaybeDef : FunDef := Lary.allocMaybeDef c structs

/-- `void RemoveLast()`: drop the last element (out of its indexes first). -/
def removeLastDef (unxref : Option Ident) : FunDef := Lary.removeLastDef c unxref

/-- `void RemoveAll()`: no elements in use. -/
def removeAllDef (unxref : Option Ident) : FunDef := Lary.removeAllDef c unxref

/-- `uint32_t rowid_Get(row)`: the index of element `row`, `0` when `row` is
no element of the array. -/
def rowidGetDef : FunDef :=
  c.fnP "rowid_Get" [("row", c.eT)] (some (.scalar .u32)) [u32L "_i", u32L "_r"]
    [ .forN "_i" (.lit bound)
        (blk [when (eq (.addr (.idx (arr c) (.var "_i"))) (rv "row")) [set (lv "_r") (rv "_i")]])
    , ret (rv "_r") ]

/-- The fixed form: the existing three functions and `Max`. -/
def emitF : Emit := { emit c bound with funs := (emit c bound).funs ++ [maxDef c bound] }

/-- The counted form. -/
def emitV (unxref : Option Ident) : Emit where
  ownerFields := [(nF c, .scalar .u32)]
  funs := [maxDef c bound, nVDef c, emptyQDef c, findVDef c, qFindDef c, allocMemDef c bound,
           allocMaybeDef c structs, Tpool.allocDef c, removeLastDef c unxref, removeAllDef c unxref,
           rowidGetDef c bound]

end Inlary

end Amcc.Gen
