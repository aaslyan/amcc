import Amcc.Gen.Thash

/-!
# `Thash open:Y`: an open-addressing hash index, growing inside the insert

AMCC's own variant of `Thash` (`dmmeta.thash … open:Y`, recorded in
`docs/DIVERGENCE.md`): the same API and the same view (a finite map from key
to row) as the chained table (`Amcc/Gen/Thash.lean`), stored for speed. A
chained `Find` reads the key and the link of every row on its chain, rows
scattered in memory; here a probe reads only the slot array until a slot's
cached hash matches.

The owner holds a heap array of slots `<f>_slots`, its length
`<f>_slots_n` (a power of two, or `0` before the first insert) and the count
`<f>_n`. A slot (`<Owner>_<f>_slot`) holds a row pointer and that row's hash,
next to each other. The element holds its stored hash `$xfname_hashval` and
a membership flag `$xfname_in`.

* Linear probing from the home slot `hash & (slots_n - 1)`.
* `Find(key)` and `InsertMaybe(row)` run one probe: past slots holding other
  keys, to a row of the key (`Find` returns it; `InsertMaybe` refuses,
  `false`) or to an empty slot (`Find` returns `NULL`; `InsertMaybe` puts the
  row there). A row is read only when its slot's cached hash is the key's.
* `Remove(row)` probes for the row's slot and closes the gap by backward
  shift: each later slot of the cluster moves into the hole unless that
  would put it before its home slot. No tombstones.
* `Reserve(n)` = `AbsReserve(n_ + n)`; `AbsReserve(n)` keeps the load at most
  one half: it doubles `n` (the slots wanted), and when `slots_n` is fewer
  it allocates the next power of two at least that (at least 4) of empty slots, reinserts every row by its cached hash,
  and frees the old array. A refused allocation traps, as in the chained
  table. `InsertMaybe` calls `Reserve(1)` before probing, so it grows
  exactly as the chained table does.
-/

namespace Amcc.Gen.Ohash

open CSubset Amcc.Gen

variable (c : FieldCtx) (key : Ident) (kt : ScalarTy)

def hashF := c.xfN "hashval"
def inF := c.xfN "in"

/-- The slot struct: a row pointer and its hash. Its two field names begin
with `_`, which no schema name does (`Dmmeta.check`), so they are none of
an index's or a row's names — what the xref proofs need of a block of
records (`IxSpec.auxF`). -/
def slotS : Ident := s!"{c.owner}_{c.fld}_slot"
def rowF : Ident := "_row"
def hcF : Ident := "_hash"

def slotDef : StructDef := { name := slotS c, fields := [(rowF, .ptr (.strct c.elem)), (hcF, .scalar .u32)] }

/-- The slot array's type. -/
def arrTy : Ty := .arr (.strct (slotS c)) heapBound
def slotsTy : Ty := .ptr (arrTy c)
def slotsL (x : Ident) : LocalDef := { name := x, ty := .ptr (arrTy c), init := .null (arrTy c) }

/-- `s[i]`, `s[i].row`, `s[i].hash`. -/
def at_ (s i : Ident) : LVal := .idx (.deref s) (.var i)
def rowAt (s i : Ident) : LVal := .fld (at_ s i) rowF
def hcAt (s i : Ident) : LVal := .fld (at_ s i) hcF

/-- `(i + 1) & m`: the next slot. -/
def nextE (i : Ident) : Expr := .bin .band (add (rv i) (u32l 1)) (rv "_m")

/-- The probe's test: a row, and not one of the key (`h`, `kE`). -/
def probeG (h : Ident) (kE : Expr) : Expr :=
  land (notNull "_e" c.elem) (lnot (land (eq (.rd (hcAt "_s" "_i")) (rv h)) (eq (rf "_e" key) kE)))

/-- One probe step: the next slot, and its row. -/
def stepSS : List Stmt := [set (lv "_i") (nextE "_i"), set (lv "_e") (.rd (rowAt "_s" "_i"))]

def absReserveDef : FunDef :=
  c.fnP "AbsReserve" [("n", .scalar .u32)] none
    [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_m", u32L "_h", u32L "_it", u32L "_bd",
     slotsL c "_os", slotsL c "_ns", ptrL "_e" c.elem]
    [ set (lv "n") (add (rv "n") (rv "n"))
    , set (lv "_old") (c.rpf "slots_n")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nb") (u32l 4)
      , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
      , .alloc "_ns" (arrTy c) (some (.var "_nb"))
      , when (eq (rv "_ns") (.null (arrTy c))) [.trap trapNoMem]
      , set (lv "_os") (c.rpf "slots")
      , set (lv "_m") (sub (rv "_nb") (u32l 1))
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , .forN "_i" (.var "_old") (blk
        [ set (lv "_e") (.rd (rowAt "_os" "_i"))
        , when (notNull "_e" c.elem)
          [ set (lv "_h") (.rd (hcAt "_os" "_i"))
          , set (lv "_j") (.bin .band (rv "_h") (rv "_m"))
          , loopW "_it" (.var "_bd") (ne (.rd (rowAt "_ns" "_j")) (nul c.elem))
            [ set (lv "_j") (nextE "_j") ]
          , set (rowAt "_ns" "_j") (rv "_e")
          , set (hcAt "_ns" "_j") (rv "_h") ] ])
      , when (lt (u32l 0) (rv "_old")) [.free "_os" (arrTy c)]
      , set (c.pf "slots") (rv "_ns")
      , set (c.pf "slots_n") (rv "_nb") ] ]

def reserveDef : FunDef :=
  c.fnP "Reserve" [("n", .scalar .u32)] none []
    [when (lt (c.rpf "slots_n") (add (add (c.rpf "n") (rv "n")) (add (c.rpf "n") (rv "n"))))
      [call (c.fn "AbsReserve") (c.args ++ [add (c.rpf "n") (rv "n")])]]

/-- `AbsReserveMaybe(n)`: `AbsReserve(n)` that answers instead of stopping.
With `2·n ≤ slots_n` it answers `true` and changes nothing; else it asks the
allocator for the next power of two at least `2·n` (at least 4) slots, and if
refused it answers `false` having changed nothing; else it reinserts every row
by its cached hash, frees the old array, updates the owner, and answers `true`. -/
def absReserveMaybeDef : FunDef :=
  c.fnP "AbsReserveMaybe" [("n", .scalar .u32)] (some (.scalar .bool))
    [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_m", u32L "_h", u32L "_it", u32L "_bd",
     slotsL c "_os", slotsL c "_ns", ptrL "_e" c.elem]
    [ set (lv "n") (add (rv "n") (rv "n"))
    , set (lv "_old") (c.rpf "slots_n")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nb") (u32l 4)
      , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
      , .alloc "_ns" (arrTy c) (some (.var "_nb"))
      , when (eq (rv "_ns") (.null (arrTy c))) [ret (bl false)]
      , set (lv "_os") (c.rpf "slots")
      , set (lv "_m") (sub (rv "_nb") (u32l 1))
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , .forN "_i" (.var "_old") (blk
        [ set (lv "_e") (.rd (rowAt "_os" "_i"))
        , when (notNull "_e" c.elem)
          [ set (lv "_h") (.rd (hcAt "_os" "_i"))
          , set (lv "_j") (.bin .band (rv "_h") (rv "_m"))
          , loopW "_it" (.var "_bd") (ne (.rd (rowAt "_ns" "_j")) (nul c.elem))
            [ set (lv "_j") (nextE "_j") ]
          , set (rowAt "_ns" "_j") (rv "_e")
          , set (hcAt "_ns" "_j") (rv "_h") ] ])
      , when (lt (u32l 0) (rv "_old")) [.free "_os" (arrTy c)]
      , set (c.pf "slots") (rv "_ns")
      , set (c.pf "slots_n") (rv "_nb") ]
    , ret (bl true) ]

/-- `Release()`: precondition the hash is empty (`n == 0`); frees the slot
array if allocated (`slots_n > 0`) and resets `slots = NULL`, `slots_n = 0`.
A no-op when unallocated (`slots_n == 0`). -/
def releaseDef : FunDef :=
  c.fnP "Release" [] none [u32L "_old", slotsL c "_os"]
    [ set (lv "_old") (c.rpf "slots_n")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_os") (c.rpf "slots")
      , .free "_os" (arrTy c)
      , set (c.pf "slots") (.null (arrTy c))
      , set (c.pf "slots_n") (u32l 0) ] ]

def insertMaybeDef : FunDef :=
  c.fnP "InsertMaybe" [("row", c.eT)] (some (.scalar .bool))
    [boolL "_ret", u32L "_h", u32L "_m", u32L "_i", u32L "_it", u32L "_bd", slotsL c "_s", ptrL "_e" c.elem]
    [ set (lv "_ret") (bl true)
    , when (lnot (rf "row" (inF c)))
      [ callTo "_h" (c.fn "Hash") [rf "row" key]
      , set (fx "row" (hashF c)) (rv "_h")
      , when (le (c.rpf "slots_n") (add (c.rpf "n") (c.rpf "n"))) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
      , set (lv "_m") (sub (c.rpf "slots_n") (u32l 1))
      , set (lv "_s") (c.rpf "slots")
      , set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
      , set (lv "_e") (.rd (rowAt "_s" "_i"))
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , loopW "_it" (.var "_bd") (probeG c key "_h" (rf "row" key)) stepSS
      , when (notNull "_e" c.elem) [set (lv "_ret") (bl false)]
      , when (rv "_ret")
        [ set (rowAt "_s" "_i") (rv "row")
        , set (hcAt "_s" "_i") (rv "_h")
        , set (fx "row" (inF c)) (bl true)
        , set (c.pf "n") (add (c.rpf "n") (u32l 1)) ] ]
    , ret (rv "_ret") ]

def findDef : FunDef :=
  c.fnP "Find" [("key", .scalar kt)] (some c.eT)
    [u32L "_h", u32L "_m", u32L "_i", u32L "_it", u32L "_bd", slotsL c "_s", ptrL "_e" c.elem]
    [ when (eq (c.rpf "slots_n") (u32l 0)) [ret c.enul]
    , callTo "_h" (c.fn "Hash") [rv "key"]
    , set (lv "_m") (sub (c.rpf "slots_n") (u32l 1))
    , set (lv "_s") (c.rpf "slots")
    , set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
    , set (lv "_e") (.rd (rowAt "_s" "_i"))
    , set (lv "_bd") (add (c.rpf "n") (u32l 1))
    , loopW "_it" (.var "_bd") (probeG c key "_h" (rv "key")) stepSS
    , ret (rv "_e") ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none
    [u32L "_h", u32L "_m", u32L "_i", u32L "_j", u32L "_hole", u32L "_it", u32L "_bd", slotsL c "_s", ptrL "_e" c.elem]
    [ when (rf "row" (inF c))
      [ set (lv "_m") (sub (c.rpf "slots_n") (u32l 1))
      , set (lv "_s") (c.rpf "slots")
      , set (lv "_i") (.bin .band (rf "row" (hashF c)) (rv "_m"))
      , set (lv "_e") (.rd (rowAt "_s" "_i"))
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , loopW "_it" (.var "_bd") (ne (rv "_e") (rv "row")) stepSS
      , set (lv "_hole") (rv "_i")
      , set (lv "_j") (nextE "_i")
      , set (lv "_e") (.rd (rowAt "_s" "_j"))
      , set (lv "_bd") (c.rpf "n")
      , loopW "_it" (.var "_bd") (notNull "_e" c.elem)
        [ set (lv "_h") (.rd (hcAt "_s" "_j"))
        , when (le (.bin .band (sub (rv "_j") (rv "_hole")) (rv "_m"))
                   (.bin .band (sub (rv "_j") (.bin .band (rv "_h") (rv "_m"))) (rv "_m")))
          [ set (rowAt "_s" "_hole") (rv "_e")
          , set (hcAt "_s" "_hole") (rv "_h")
          , set (lv "_hole") (rv "_j") ]
        , set (lv "_j") (nextE "_j")
        , set (lv "_e") (.rd (rowAt "_s" "_j")) ]
      , set (rowAt "_s" "_hole") c.enul
      , set (fx "row" (inF c)) (bl false)
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ]

def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]
def inHashQDef : FunDef := c.fnR "InHashQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (inF c))]

def emit : Emit where
  ownerFields := [(c.pfN "slots", slotsTy c), (c.pfN "slots_n", .scalar .u32), (c.pfN "n", .scalar .u32)]
  elemFields := [(hashF c, .scalar .u32), (inF c, .scalar .bool)]
  structs := [slotDef c]
  funs := [Thash.hashDef c kt, absReserveDef c, reserveDef c, absReserveMaybeDef c, releaseDef c, insertMaybeDef c key,
           findDef c key kt, removeDef c, nDef c, inHashQDef c]

end Amcc.Gen.Ohash
