import Amcc.Gen.Seq

/-!
# `Thash`: `amc`'s chained hash index, growing inside the insert

`cpp/amc/thash.cpp`, non-linear case, `dmmeta.thash unique:Y`. The owner
holds a heap array of chain heads `<f>_buckets_elems`, its length
`<f>_buckets_n` (a power of two) and the count `<f>_n`; the element holds the
chain link `$xfname_next`, its stored hash `$xfname_hashval` and a membership
flag `$xfname_in`.

* `InsertMaybe(row)`: on a row not yet in, store its hash, `Reserve(1)`,
  refuse (`false`) if another row has the key, else push it on its chain.
  A row already in returns `true`, as in `amc`.
* `Reserve(n)` = `AbsReserve(n_ + n)`; `AbsReserve(n)` grows the bucket
  array to the next power of two at least `n` (at least 4) when `n` exceeds
  it, relinking every row by its stored hash, and frees the old array. A
  refused allocation traps, as `amc`'s `FatalErrorExit("out_of_memory")`
  stops the process.
* `Find(key)`, `Remove(row)`, `N()`.

What the subset changes: the zero state is the empty index (no buckets until
the first insert; `amc`'s `Init` allocates 4 up front); membership is a flag;
the chain unlink branches on "head or predecessor" instead of a pointer to a
pointer; and the hash is `bswap32(hi32((k ^ (k >> 33)) · 0xBF58476D1CE4E5B9))` rather than `amc`'s
`u64_Hash` (CRC32C, which the subset cannot express without a table) —
recorded in `docs/DIVERGENCE.md`.
-/

namespace Amcc.Gen.Thash

open CSubset Amcc.Gen

variable (c : FieldCtx) (key : Ident) (kt : ScalarTy)

def nextF := c.xfN "next"
def hashF := c.xfN "hashval"
def inF := c.xfN "in"

/-- The bucket array's type. -/
def arrTy : Ty := .arr (.ptr (.strct c.elem)) heapBound
def bucketsTy : Ty := .ptr (arrTy c)
def bucketsL (x : Ident) : LocalDef := { name := x, ty := .ptr (arrTy c), init := .null (arrTy c) }

/-- Stafford Mix13 multiplier used by `hashDef`. -/
def hashMul : UInt64 := 0xBF58476D1CE4E5B9

/-- `bswap32(hi32((x ^ (x >> 33)) · hashMul))`:
putting the top bytes of the 64-bit product in the low bits means
`& (buckets_n - 1)` takes the most-mixed bytes at every power-of-two table
size (GCC compiles the byte swap to a single `bswap` instruction). Spreads
sequential, strided, and random keys alike in pure CSubset. -/
def hashMixExpr (x : Expr) : Expr :=
  .bin .mul (.bin .bxor x (.bin .shr x (.lit (.u64 33)))) (.lit (.u64 hashMul))

def hashExpr (h : Expr) : Expr :=
  .bin .bor
    (.bin .bor (.bin .shl (.bin .band h (.lit (.u32 0xFF))) (.lit (.u32 24)))
               (.bin .shl (.bin .band h (.lit (.u32 0xFF00))) (.lit (.u32 8))))
    (.bin .bor (.bin .band (.bin .shr h (.lit (.u32 8))) (.lit (.u32 0xFF00)))
               (.bin .shr h (.lit (.u32 24))))

/-- `uint32_t Hash(key)` -/
def hashDef : FunDef :=
  c.fnR "Hash" [("key", .scalar kt)] (some (.scalar .u32)) [u64L "_x", u32L "_h"]
    [ set (lv "_x") (.cast .u64 (rv "key"))
    , set (lv "_x") (hashMixExpr (rv "_x"))
    , set (lv "_h") (.cast .u32 (.bin .shr (rv "_x") (.lit (.u64 32))))
    , ret (hashExpr (rv "_h")) ]

def slot (b i : Ident) : LVal := .idx (.deref b) (.var i)

def absReserveDef : FunDef :=
  c.fnP "AbsReserve" [("n", .scalar .u32)] none
    [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_idx", u32L "_it", u32L "_bd",
     bucketsL c "_ob", bucketsL c "_nbk", ptrL "_e" c.elem, ptrL "_nx" c.elem]
    [ set (lv "_old") (c.rpf "buckets_n")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nb") (u32l 4)
      , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
      , .alloc "_nbk" (arrTy c) (some (.var "_nb"))
      , when (eq (rv "_nbk") (.null (arrTy c))) [.trap trapNoMem]
      , set (lv "_ob") (c.rpf "buckets_elems")
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , .forN "_i" (.var "_old") (blk
        [ set (lv "_e") (.rd (slot "_ob" "_i"))
        , loopW "_j" (.var "_bd") (notNull "_e" c.elem)
          [ set (lv "_nx") (rf "_e" (nextF c))
          , set (lv "_idx") (.bin .band (rf "_e" (hashF c)) (sub (rv "_nb") (u32l 1)))
          , set (fx "_e" (nextF c)) (.rd (slot "_nbk" "_idx"))
          , set (slot "_nbk" "_idx") (rv "_e")
          , set (lv "_e") (rv "_nx") ] ])
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "buckets_elems") (rv "_nbk")
      , set (c.pf "buckets_n") (rv "_nb") ] ]

def reserveDef : FunDef :=
  c.fnP "Reserve" [("n", .scalar .u32)] none []
    [when (lt (c.rpf "buckets_n") (add (c.rpf "n") (rv "n")))
      [call (c.fn "AbsReserve") (c.args ++ [add (c.rpf "n") (rv "n")])]]

/-- `AbsReserveMaybe(n)`: `AbsReserve(n)` that answers instead of stopping.
With `n ≤ buckets_n` it answers `true` and changes nothing; else it asks the
allocator for the next power of two at least `n` (at least 4) buckets, and if
refused it answers `false` having changed nothing; else it rehashes every row
by its stored hash, frees the old array, updates the owner, and answers `true`. -/
def absReserveMaybeDef : FunDef :=
  c.fnP "AbsReserveMaybe" [("n", .scalar .u32)] (some (.scalar .bool))
    [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_idx", u32L "_it", u32L "_bd",
     bucketsL c "_ob", bucketsL c "_nbk", ptrL "_e" c.elem, ptrL "_nx" c.elem]
    [ set (lv "_old") (c.rpf "buckets_n")
    , when (lt (rv "_old") (rv "n"))
      [ set (lv "_nb") (u32l 4)
      , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
      , .alloc "_nbk" (arrTy c) (some (.var "_nb"))
      , when (eq (rv "_nbk") (.null (arrTy c))) [ret (bl false)]
      , set (lv "_ob") (c.rpf "buckets_elems")
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , .forN "_i" (.var "_old") (blk
        [ set (lv "_e") (.rd (slot "_ob" "_i"))
        , loopW "_j" (.var "_bd") (notNull "_e" c.elem)
          [ set (lv "_nx") (rf "_e" (nextF c))
          , set (lv "_idx") (.bin .band (rf "_e" (hashF c)) (sub (rv "_nb") (u32l 1)))
          , set (fx "_e" (nextF c)) (.rd (slot "_nbk" "_idx"))
          , set (slot "_nbk" "_idx") (rv "_e")
          , set (lv "_e") (rv "_nx") ] ])
      , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
      , set (c.pf "buckets_elems") (rv "_nbk")
      , set (c.pf "buckets_n") (rv "_nb") ]
    , ret (bl true) ]

/-- `Release()`: precondition the hash is empty (`n == 0`); frees the bucket
array if allocated (`buckets_n > 0`) and resets `buckets_elems = NULL`,
`buckets_n = 0`. A no-op when unallocated (`buckets_n == 0`). -/
def releaseDef : FunDef :=
  c.fnP "Release" [] none [u32L "_old", bucketsL c "_ob"]
    [ set (lv "_old") (c.rpf "buckets_n")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (c.rpf "buckets_elems")
      , .free "_ob" (arrTy c)
      , set (c.pf "buckets_elems") (.null (arrTy c))
      , set (c.pf "buckets_n") (u32l 0) ] ]

/-- The search of a chain for a row with `row`'s key, scalar key. -/
def dupLoop : Stmt :=
  loopW "_it" (.var "_bd") (land (notNull "_e" c.elem) (rv "_ret"))
    [ ifte (eq (rf "_e" key) (rf "row" key)) [set (lv "_ret") (bl false)] [set (lv "_e") (rf "_e" (nextF c))] ]

/-- `InsertMaybe`, given how the row's key goes to `Hash` (`harg`), the
duplicate search (`dup`) and the locals it adds (`xs`). -/
def insertMaybeG (harg : Expr) (dup : Stmt) (xs : List LocalDef) : FunDef :=
  c.fnP "InsertMaybe" [("row", c.eT)] (some (.scalar .bool))
    ([boolL "_ret", u32L "_idx", u32L "_it", u32L "_bd", bucketsL c "_b", ptrL "_e" c.elem] ++ xs)
    [ set (lv "_ret") (bl true)
    , when (lnot (rf "row" (inF c)))
      [ callTo "_idx" (c.fn "Hash") [harg]
      , set (fx "row" (hashF c)) (rv "_idx")
      , when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
      , set (lv "_idx") (.bin .band (rf "row" (hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
      , set (lv "_b") (c.rpf "buckets_elems")
      , set (lv "_e") (.rd (slot "_b" "_idx"))
      , set (lv "_bd") (add (c.rpf "n") (u32l 1))
      , dup
      , when (rv "_ret")
        [ set (fx "row" (nextF c)) (.rd (slot "_b" "_idx"))
        , set (slot "_b" "_idx") (rv "row")
        , set (fx "row" (inF c)) (bl true)
        , set (c.pf "n") (add (c.rpf "n") (u32l 1)) ] ]
    , ret (rv "_ret") ]

def insertMaybeDef : FunDef := insertMaybeG c (rf "row" key) (dupLoop c key) []

/-- `InsertMaybe` of a `unique:N` hash (card `thash-nonunique`), given how the
row's key goes to `Hash` (`harg`): no duplicate search, the row is pushed on
its chain, and the answer is `true` (`amc`: `if (thash.unique)` guards the
scan). -/
def insertMaybeNuG (harg : Expr) : FunDef :=
  c.fnP "InsertMaybe" [("row", c.eT)] (some (.scalar .bool)) [boolL "_ret", u32L "_idx", bucketsL c "_b"]
    [ set (lv "_ret") (bl true)
    , when (lnot (rf "row" (inF c)))
      [ callTo "_idx" (c.fn "Hash") [harg]
      , set (fx "row" (hashF c)) (rv "_idx")
      , when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
      , set (lv "_idx") (.bin .band (rf "row" (hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
      , set (lv "_b") (c.rpf "buckets_elems")
      , set (fx "row" (nextF c)) (.rd (slot "_b" "_idx"))
      , set (slot "_b" "_idx") (rv "row")
      , set (fx "row" (inF c)) (bl true)
      , set (c.pf "n") (add (c.rpf "n") (u32l 1)) ]
    , ret (rv "_ret") ]

def insertMaybeNuDef : FunDef := insertMaybeNuG c (rf "row" key)

/-- `Find`, given the key's parameter type, the walk of the chain from `_e`
(`scan`) and the locals it adds (`xs`). -/
def findG (kty : ValTy) (scan : List Stmt) (xs : List LocalDef) : FunDef :=
  c.fnP "Find" [("key", kty)] (some c.eT)
    ([u32L "_idx", u32L "_it", u32L "_bd", bucketsL c "_b", ptrL "_e" c.elem] ++ xs)
    ([ when (eq (c.rpf "buckets_n") (u32l 0)) [ret c.enul]
     , callTo "_idx" (c.fn "Hash") [rv "key"]
     , set (lv "_idx") (.bin .band (rv "_idx") (sub (c.rpf "buckets_n") (u32l 1)))
     , set (lv "_b") (c.rpf "buckets_elems")
     , set (lv "_e") (.rd (slot "_b" "_idx"))
     , set (lv "_bd") (add (c.rpf "n") (u32l 1)) ] ++ scan ++
     [ ret (rv "_e") ])

def findDef : FunDef :=
  findG c (.scalar kt)
    [ loopW "_it" (.var "_bd") (land (notNull "_e" c.elem) (ne (rf "_e" key) (rv "key")))
      [ set (lv "_e") (rf "_e" (nextF c)) ] ] []

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none
    [u32L "_idx", u32L "_it", u32L "_bd", bucketsL c "_b", ptrL "_e" c.elem]
    [ when (rf "row" (inF c))
      [ set (lv "_idx") (.bin .band (rf "row" (hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
      , set (lv "_b") (c.rpf "buckets_elems")
      , set (lv "_e") (.rd (slot "_b" "_idx"))
      , ifte (eq (rv "_e") (rv "row"))
        [ set (slot "_b" "_idx") (rf "row" (nextF c)) ]
        [ set (lv "_bd") (add (c.rpf "n") (u32l 1))
        , loopW "_it" (.var "_bd") (land (notNull "_e" c.elem) (ne (rf "_e" (nextF c)) (rv "row")))
          [ set (lv "_e") (rf "_e" (nextF c)) ]
        , when (notNull "_e" c.elem) [set (fx "_e" (nextF c)) (rf "row" (nextF c))] ]
      , set (fx "row" (nextF c)) c.enul
      , set (fx "row" (inF c)) (bl false)
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ]

def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]
def inHashQDef : FunDef := c.fnR "InHashQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (inF c))]

/-! ## The rest (card `thash-rest`): `EmptyQ`, `FindX`, `FindRemove`

Over `Find` and `Remove`, for any key: `FindX` traps when no row has the key
(`amc`'s `vrfy`, `key_error`); `FindRemove` takes out the row `Find` answers
(`amc` walks the chain once; the row is the same). An empty table answers
at once. -/

/-- The trap `FindX` stops with when no row has the key. -/
def trapKey : Nat := 6

def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "n") (u32l 0))]

def findXG (kty : ValTy) : FunDef :=
  c.fnP "FindX" [("key", kty)] (some c.eT) [ptrL "_r" c.elem]
    [ when (eq (c.rpf "n") (u32l 0)) [.trap trapKey]
    , callTo "_r" (c.fn "Find") (c.args ++ [rv "key"])
    , when (isNull "_r" c.elem) [.trap trapKey]
    , ret (rv "_r") ]

def findRemoveG (kty : ValTy) : FunDef :=
  c.fnP "FindRemove" [("key", kty)] (some c.eT) [ptrL "_r" c.elem]
    [ when (eq (c.rpf "n") (u32l 0)) [ret c.enul]
    , callTo "_r" (c.fn "Find") (c.args ++ [rv "key"])
    , when (notNull "_r" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_r"])]
    , ret (rv "_r") ]


/-! ## A string key (card `thash-strkey`)

The key is an `rpascal` `Smallstr` field `k` of the element: the bytes
`k[0 .. n_k)`. `Find` takes it as a span (`amc`'s `const algo::strptr&`);
two keys are equal when `span_eq` says so (same length, same bytes). The
hash is FNV-1a over the bytes, `h = (h ^ b) * 16777619` from `2166136261`,
where `amc` uses CRC32C (`docs/DIVERGENCE.md`). `AbsReserve` and `Remove`
use the stored hash and are the scalar ones. -/

/-- `amcc_span_of(x->k, 0, x->n_k)`: a row's key as a span. -/
def keySpan (x : Ident) : Expr := .spanOf (fx x key) (u32l 0) (.cast .u32 (rf x ("n_" ++ key)))

/-- `uint32_t Hash(amcc_span key)`: FNV-1a. -/
def hashStrDef : FunDef :=
  c.fnR "Hash" [("key", .span)] (some (.scalar .u32)) [u32L "_h", u32L "_i", u32L "_n"]
    [ set (lv "_h") (u32l 2166136261)
    , set (lv "_n") (.spanLen (rv "key"))
    , .forN "_i" (.var "_n") (blk
      [ set (lv "_h") (.bin .mul (.bin .bxor (rv "_h") (.cast .u32 (.spanAt (rv "key") (rv "_i")))) (u32l 16777619)) ])
    , ret (rv "_h") ]

/-- The duplicate search, string key: `span_eq` on the two rows' keys. -/
def dupStr : Stmt :=
  loopW "_it" (.var "_bd") (land (notNull "_e" c.elem) (rv "_ret"))
    [ callTo "_eq" "span_eq" [keySpan key "_e", keySpan key "row"]
    , ifte (rv "_eq") [set (lv "_ret") (bl false)] [set (lv "_e") (rf "_e" (nextF c))] ]

def insertMaybeStrDef : FunDef := insertMaybeG c (keySpan key "row") (dupStr c key) [boolL "_eq"]

def insertMaybeNuStrDef : FunDef := insertMaybeNuG c (keySpan key "row")

/-- The walk, string key: until `span_eq` holds or the chain ends. -/
def scanStr : List Stmt :=
  [ set (lv "_eq") (bl false)
  , loopW "_it" (.var "_bd") (land (notNull "_e" c.elem) (lnot (rv "_eq")))
    [ callTo "_eq" "span_eq" [keySpan key "_e", rv "key"]
    , when (lnot (rv "_eq")) [set (lv "_e") (rf "_e" (nextF c))] ] ]

def findStrDef : FunDef := findG c .span (scanStr c key) [boolL "_eq"]

def emitStr (uniq : Bool := true) : Emit where
  ownerFields := [(c.pfN "buckets_elems", bucketsTy c), (c.pfN "buckets_n", .scalar .u32),
                  (c.pfN "n", .scalar .u32)]
  elemFields := [(nextF c, .ptr (.strct c.elem)), (hashF c, .scalar .u32), (inF c, .scalar .bool)]
  funs := [hashStrDef c, absReserveDef c, reserveDef c, absReserveMaybeDef c, releaseDef c,
           if uniq then insertMaybeStrDef c key else insertMaybeNuStrDef c key, findStrDef c key,
           removeDef c, nDef c, inHashQDef c,
           emptyQDef c, findXG c .span, findRemoveG c .span]

def emit (uniq : Bool := true) : Emit where
  ownerFields := [(c.pfN "buckets_elems", bucketsTy c), (c.pfN "buckets_n", .scalar .u32),
                  (c.pfN "n", .scalar .u32)]
  elemFields := [(nextF c, .ptr (.strct c.elem)), (hashF c, .scalar .u32), (inF c, .scalar .bool)]
  funs := [hashDef c kt, absReserveDef c, reserveDef c, absReserveMaybeDef c, releaseDef c,
           if uniq then insertMaybeDef c key else insertMaybeNuDef c key, findDef c key kt,
           removeDef c, nDef c, inHashQDef c,
           emptyQDef c, findXG c (.scalar kt), findRemoveG c (.scalar kt)]

end Amcc.Gen.Thash
