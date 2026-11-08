import Amcc.Gen.Thash
import Amcc.Gen.Ptrary
import Amcc.Gen.Llist

/-!
# `Cascdel`: every row of an index back to its pool (card `cascdel`)

`amc` emits `<owner>_<field>_Cascdel` for an index with a `dmmeta.cascdel`
record (`llist.cpp`, `ptrary.cpp`, `thash.cpp`): every row reachable through
the index goes to the element's pool `Delete`, whose `Unxref` takes it out
of the index (and of every other). `del` is that `Delete`: the root `Tpool`'s,
which takes the row alone.

* `Llist`: `n` rounds of `First`, then `Delete` of it (`amc`: `while (First())`).
* `Ptrary` (`unique:Y`): `n` rounds of `qLast`, then `Delete` of it — last
  to first, as `amc`; `amc` clears `n` and the flags first so that each
  `Remove` finds nothing, here the row's own `Remove` takes it out
  (`docs/DIVERGENCE.md` §4.17).
* chained `Thash`: bucket by bucket, the bucket's head while it has one (at
  most `n` times): the order of `amc`'s walk with a saved `next`.

And `Thash.GetOrCreate(key)` (`tfunc_Thash_GetOrCreate`), which also calls
the pool: for a root hash with a scalar key whose element has a root `Tpool`
(`amc` emits it when the pool and the xref exist).
-/

namespace Amcc.Gen.Cascdel

open CSubset Amcc.Gen

variable (c : FieldCtx) (del : Ident)

/-- `Llist`: `_k = n; for (_i < _k) { _r = First(); del(_r); }` -/
def llistDef : FunDef :=
  c.fnP "Cascdel" [] none [u32L "_k", u32L "_i", ptrL "_r" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , .forN "_i" (.var "_k") (blk [callTo "_r" (c.fn "First") c.args, call del [rv "_r"]]) ]

/-- `Ptrary`: `_k = n; for (_i < _k) { _r = qLast(); del(_r); }` -/
def ptraryDef : FunDef :=
  c.fnP "Cascdel" [] none [u32L "_k", u32L "_i", ptrL "_r" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , .forN "_i" (.var "_k") (blk [callTo "_r" (c.fn "qLast") c.args, call del [rv "_r"]]) ]

/-- The head of bucket `_b`. -/
def headE : Expr := .rd (Thash.slot "_a" "_b")

/-- Chained `Thash`: for each bucket, its head while it has one. -/
def thashDef : FunDef :=
  c.fnP "Cascdel" [] none [u32L "_k", u32L "_nb", u32L "_b", u32L "_j", Thash.bucketsL c "_a"]
    [ set (lv "_k") (c.rpf "n")
    , set (lv "_nb") (c.rpf "buckets_n")
    , set (lv "_a") (c.rpf "buckets_elems")
    , .forN "_b" (.var "_nb") (blk
        [ loopW "_j" (.var "_k") (ne headE c.enul) [call del [headE]] ]) ]

/-- card `tier3-small`: a `Ptr`: `_r = f; if (_r != NULL) del(_r);` (`amc` then
sets `f = NULL`, which `del`'s `Unxref` has done). -/
def ptrDef : FunDef :=
  c.fnP "Cascdel" [] none [ptrL "_r" c.elem]
    [ set (lv "_r") (.rd (fx "parent" c.fld))
    , when (notNull "_r" c.elem) [call del [rv "_r"]] ]

/-- card `tier3-last`: a `Bheap`: `_k = n; for (_i < _k) { _r = First(); del(_r); }`,
the top each round (`amc` deletes from the last slot down; `del`'s `Unxref`
takes the row out of the heap either way). The same statements as `llistDef`. -/
def bheapDef : FunDef := llistDef c del

/-! ## `Thash.GetOrCreate` -/

/-- `GetOrCreate`'s trap: `XrefMaybe` refused the new row (`amc`'s `vrfy`,
`create_error`). -/
def trapCreate : Nat := 7

variable (al xm : Ident) (key : Ident) (kt : ScalarTy)

/-- `E *GetOrCreate(key)` of a root `Thash` with a scalar key: `Find`; when
it answers `NULL`, the pool's `Alloc`, the key, `XrefMaybe`, and on its
refusal `Delete` and a trap. -/
def getOrCreateDef : FunDef :=
  c.fnR "GetOrCreate" [("key", .scalar kt)] (some c.eT) [ptrL "_r" c.elem, boolL "_ok"]
    [ callTo "_r" (c.fn "Find") [rv "key"]
    , when (isNull "_r" c.elem)
      [ callTo "_r" al []
      , set (fx "_r" key) (rv "key")
      , callTo "_ok" xm [rv "_r"]
      , when (lnot (rv "_ok")) [call del [rv "_r"], .trap trapCreate] ]
    , ret (rv "_r") ]

end Amcc.Gen.Cascdel
