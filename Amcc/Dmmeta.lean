import Amcc.CSubset.Wf

/-!
# AMCC — the ctype model

The schema model AMCC actually needs, transcribed from OpenACR's `dmmeta`.

The previous `Schema` type flattened three separate things into one record: the
*type* of a row, the *storage* that holds rows, and a capacity. It also fixed a
field's type to be a machine scalar. That last restriction is the one that
mattered — in `dmmeta`, a field's `arg` names **another ctype**, and a field
pointing at a record type is the entire basis of the relational model. Without
it none of `Upptr`, `Ptrary`, `Thash`, `Llist`, `Base` or foreign keys can even
be written down.

## The three records

Faithful to `data/dmmeta/`:

- **`Ctype`** — a named type. `dmmeta.ctype`.
- **`Field`** — belongs to a ctype, has an `arg` naming a ctype, and a
  `reftype` naming its structural role. `dmmeta.field`.
- **`Db`** — the ctypes in declaration order. Order is meaningful: it is what
  makes layout acyclic, exactly as in the C subset's obligation 2.

**Scalars are ctypes.** In `dmmeta`, `u32` is a ctype like any other, so `arg`
is uniformly a ctype name and there is no second type language. `Ctype.scalar`
distinguishes a builtin machine type from a record described by its fields.

## What is not here yet

Storage. In `amc` a pool is a *field* — `abt.FDb.target` with `reftype:Lary`
and `arg:abt.FTarget` — not a property of the ctype, and capacity belongs to
the pool field, not the row type. That is why `Ctype` has no capacity: putting
one there would repeat the mistake this file exists to correct. The pool
templates consume a pool field; they are the next step.
-/

namespace Dmmeta

abbrev Ident := String

/-! ## Reftypes

The full `dmmeta.reftype` vocabulary. The flags below are transcribed from
`data/dmmeta/reftype.ssim`; they are what the checker and the templates
dispatch on, so getting them right here is what stops each template from
re-deciding the same question differently. -/

/-- The structural role a field plays. -/
inductive Reftype where
  /-- Stored inline by value. -/
  | Val
  /-- Primary key, or a reference to another ctype's key. -/
  | Pkey
  /-- This ctype extends its `arg`. -/
  | Base
  /-- Cached pointer to a parent record — the in-memory form of a `Pkey`. -/
  | Upptr
  /-- A plain pointer to one record. -/
  | Ptr
  /-- Growable pool with **stable element addresses**. -/
  | Lary
  /-- Growable contiguous array; growth **moves** elements. -/
  | Tary
  /-- Bounded array stored inline in the parent. -/
  | Inlary
  /-- Fixed-size element allocator with a free list. -/
  | Tpool
  /-- Size-class allocator built from free lists. -/
  | Lpool
  /-- Block allocator for mostly-FIFO lifetimes. -/
  | Blkpool
  /-- Pass-through `malloc`/`free`. -/
  | Malloc
  /-- Base allocator over `sbrk`. -/
  | Sbrk
  /-- Lazily allocated value owned by its parent. -/
  | Delptr
  /-- Hash index. -/
  | Thash
  /-- Intrusive linked list. -/
  | Llist
  /-- Binary heap. -/
  | Bheap
  /-- AVL tree. -/
  | Atree
  /-- Red-Black tree (self-balancing sorted index). -/
  | Rbtree
  /-- Array of pointers. -/
  | Ptrary
  /-- Bookkeeping counter over linked records. -/
  | Count
  /-- A second name for another field of the same ctype. -/
  | Alias
  /-- Named bit range inside an integer field. -/
  | Bitfld
  /-- Character-class membership table. -/
  | Charset
  /-- Value whose lifetime is the enclosing C++ scope. -/
  | Cppstack
  /-- The field *is* a ctype, reflected. -/
  | Ctype
  /-- Command executed as a subprocess. -/
  | Exec
  /-- File-descriptor buffer. -/
  | Fbuf
  /-- Process-wide singleton. -/
  | Global
  /-- Call-out point the generated code invokes. -/
  | Hook
  /-- Command-line option. -/
  | Opt
  /-- Compiled regular expression. -/
  | Regx
  /-- Compiled SQL-style regular expression. -/
  | RegxSql
  /-- Fixed-capacity string stored inline: `rpascal`, `leftpad` or `rightpad`,
  with the shape in a `dmmeta.smallstr` record. -/
  | Smallstr
  /-- Variable-length trailing field. -/
  | Varlen
  /-- Zero-sized multi-threaded list. -/
  | ZSListMT
  /-- Union-find (disjoint-set forest over rows; not an xref index). -/
  | Ufind
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The `deriving` handler registers `BEq` but not `LawfulBEq`, and without it
`f.reftype == r` cannot be turned back into `f.reftype = r` — which every
template's well-formedness proof needs, because the generators select their
fields with `==` and the laws are stated with `=`. The same gap
`Amcc/CSubset/Value.lean` closes for `PathStep`, `Root` and `Path`. -/
instance : LawfulBEq Reftype where
  eq_of_beq {a b} h := by revert h; cases a <;> cases b <;> decide
  rfl {a} := by cases a <;> rfl

namespace Reftype

/-- `dmmeta.reftype.isval` — the field stores its value inline. -/
def isval : Reftype → Bool
  | Val | Lary | Tary | Inlary | Tpool | Lpool | Blkpool | Malloc | Sbrk
  | Alias | Bitfld | Charset | Cppstack | Fbuf | Global | Opt | Smallstr
  | Varlen => true
  | _ => false

/-- `dmmeta.reftype.isxref` — the field is an index over another ctype's
records, maintained as those records come and go. -/
def isxref : Reftype → Bool
  | Thash | Llist | Bheap | Atree | Rbtree => true
  | _ => false

/-- `dmmeta.reftype.usebasepool` — the field obtains memory from a base pool,
so `dmmeta.basepool` composition applies to it. -/
def usebasepool : Reftype → Bool
  | Lary | Tary | Tpool | Lpool | Blkpool | Delptr | Thash | Bheap | Ptrary
  | Fbuf => true
  | _ => false

/-- `dmmeta.reftype.up` — the field points *up*, at a parent record. -/
def up : Reftype → Bool
  | Pkey | Base | Upptr | Regx | RegxSql => true
  | _ => false

/-- Storage provider: a field of this reftype is where records live. -/
def ispool : Reftype → Bool
  | Lary | Tary | Inlary | Tpool | Lpool | Blkpool | Malloc | Sbrk => true
  | _ => false

/-- **Does this field contribute to its ctype's layout?**

If so, the `arg` must be a ctype declared *earlier*, which is what makes
nest nesting acyclic — the schema-level form of the C subset's obligation 2.

`Val` and `Base` embed the argument outright. `Inlary` embeds a bounded array
of it. Everything else reaches its argument through a pointer, a pool, or an
index, so it needs the *name* but not the layout — which is exactly why a
self-referential list or an up-pointer to the enclosing ctype is legal. -/
def layoutDep : Reftype → Bool
  | Val | Base | Inlary => true
  | _ => false

/-- Does a field of this reftype provide **stable addresses** to the records
it stores?

The distinction that decides whether intrusive structures may be built over a
pool: `Lary` adds levels and never moves an element, `Tary` reallocates and
does. `Amcc.Spec.Pool.moving_not_stable` is the proof that the difference is
real rather than stylistic. -/
def stableAddresses : Reftype → Bool
  | Lary | Inlary | Tpool | Lpool | Blkpool => true
  | _ => false

/-- **Does this reftype require its `arg` to be a record?**

A pointer to a machine scalar and an index over machine scalars are both
meaningless — there is no record to point at or to thread — and every template
that emits one assumes a struct. Without this clause `Dmmeta.check` accepted
an `Upptr` at `u64` and the generated program failed `CSubset.Wf.check` with
four type errors: the emitted `row->f = NULL` has type `parent *` where the
struct field has type `uint64_t *`.

`Pkey` is deliberately **absent**: a key *is* a machine scalar in the common
case, and `fieldTy` lowers it to the scalar rather than to a pointer. -/
def needsRecordArg : Reftype → Bool
  | Upptr | Ptr | Thash | Llist | Bheap | Atree | Rbtree | Ptrary | Ufind => true
  | _ => false

/-- The reftype's name, for error messages. A plain function rather than
`repr`: `Repr` produces a `Std.Format`, and rendering one does not reduce in
the kernel, which would cost every checker test in this file its `rfl`. -/
def name : Reftype → String
  | Val => "Val" | Pkey => "Pkey" | Base => "Base" | Upptr => "Upptr"
  | Ptr => "Ptr" | Lary => "Lary" | Tary => "Tary" | Inlary => "Inlary"
  | Tpool => "Tpool" | Lpool => "Lpool" | Blkpool => "Blkpool"
  | Malloc => "Malloc" | Sbrk => "Sbrk" | Delptr => "Delptr"
  | Thash => "Thash" | Llist => "Llist" | Bheap => "Bheap" | Atree => "Atree"
  | Rbtree => "Rbtree" | Ptrary => "Ptrary" | Count => "Count"
  | Alias => "Alias" | Bitfld => "Bitfld" | Charset => "Charset"
  | Cppstack => "Cppstack" | Ctype => "Ctype" | Exec => "Exec"
  | Fbuf => "Fbuf" | Global => "Global" | Hook => "Hook" | Opt => "Opt"
  | Regx => "Regx" | RegxSql => "RegxSql" | Smallstr => "Smallstr"
  | Varlen => "Varlen" | ZSListMT => "ZSListMT" | Ufind => "Ufind"

/-- The whole vocabulary, in `dmmeta/reftype.ssim`'s order plus AMCC extensions (`Ufind`). Written out rather
than derived because a front end has to turn a *name* back into a reftype, and
the two directions must not drift: `Checks` below pins that `all` has **all
thirty-seven** entries and that `name` is injective on it, so a new constructor
that is not added here fails the count. -/
def all : List Reftype :=
  [ Val, Pkey, Base, Upptr, Ptr, Lary, Tary, Inlary, Tpool, Lpool, Blkpool
  , Malloc, Sbrk, Delptr, Thash, Llist, Bheap, Atree, Rbtree, Ptrary, Count
  , Alias, Bitfld, Charset, Cppstack, Ctype, Exec, Fbuf, Global, Hook, Opt
  , Regx, RegxSql, Smallstr, Varlen, ZSListMT, Ufind ]

/-- The reftype with this name, if there is one. -/
def ofName? (s : String) : Option Reftype := all.find? (fun r => r.name == s)

end Reftype

/-! ## The records -/

/-- `dmmeta.field`. `arg` names a **ctype**, which may be a builtin scalar or
another record — that uniformity is the whole point. -/
structure Field where
  name    : Ident
  /-- The ctype this field's value is drawn from. -/
  arg     : Ident
  reftype : Reftype
  /-- `comment:`, carried for the round trip. -/
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- `dmmeta.ctype`. A builtin machine type carries `scalar`; a record carries
fields. -/
structure Ctype where
  name   : Ident
  /-- `some t` for a builtin machine type, `none` for a record. -/
  scalar : Option CSubset.ScalarTy := none
  fields : List Field := []
  /-- `comment:`, carried for the round trip. -/
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited

/-! ## Per-field attribute records — the join

A field's *shape* does not live in `dmmeta.field`. It lives in a table of its
own, keyed by the field: `dmmeta.inlary` carries an array bound,
`dmmeta.smallstr` carries a length and a padding discipline, and `bitfld`,
`charset`, `lenfld`, `substr` and `fconst` are all that same shape. Joining
one onto a field is therefore a *mechanism*, not a per-reftype chore, and it
is written once here:

- `AttrTag` names the table, so `Reftype.needsAttr` can say which record a
  reftype requires without naming its contents;
- `AttrData` carries the payload, one constructor per table;
- `Db.attr?` is the join, and the typed views below (`inlaryMax?`,
  `smallstr?`) are the only thing a client sees;
- `checkAttr` is the single checker clause: **a field that claims a reftype
  whose attribute record is missing is a named error**, for every table at
  once.

Adding the next table is one `AttrTag`, one `AttrData` constructor, one typed
view, one `checkAttrData` arm, and one reader/printer head. Nothing else moves.
-/

/-- Which `dmmeta` attribute table a record belongs to. -/
inductive AttrTag where
  /-- `dmmeta.inlary` — the bound on an inline array. -/
  | inlary
  /-- `dmmeta.smallstr` — the length and padding of an inline string. -/
  | smallstr
  /-- `dmmeta.sortfld` — the field an `Atree`, `Rbtree` or `Bheap` orders by. -/
  | sortfld
  /-- `dmmeta.thash` — the field a `Thash` hashes, whether it is unique, and
  (AMCC's own) whether it is open-addressed. -/
  | thash
  /-- `dmmeta.llist` — which of a list's optional parts are kept. -/
  | llist
  /-- `dmmeta.tary` — whether a `Tary` gets functions copying from an array
  pointer (`aliased`). -/
  | tary
  /-- `dmmeta.xref` — when a row enters an index, and through which
  up-pointer its parent is reached. -/
  | xref
  /-- `dmmeta.ptrary` — whether a `Ptrary` holds a row at most once, and
  whether it is heap-like (card `ptrary`). -/
  | ptrary
  /-- `dmmeta.fbuf` — a byte buffer's capacity and kind (card `fbuf`). -/
  | fbuf
  /-- `dmmeta.cascdel` — the index gets `Cascdel`, deleting its rows (card `cascdel`). -/
  | cascdel
  /-- `dmmeta.bitfld` — a run of bits inside an integer field (card `tier3-small`). -/
  | bitfld
  /-- `dmmeta.charset` — the characters a `Charset` field matches (card `tier4`). -/
  | charset
  /-- `dmmeta.fbitset` — an integer `Val` field is a bit set (card `tier5-triage`). -/
  | fbitset
  /-- `dmmeta.pmaskfld` — an integer `Val` field is a presence mask (card `tier5-triage`). -/
  | pmaskfld
  /-- `dmmeta.fsort` — an array field gets sort functions by a field of its element (card `t5c`). -/
  | fsort
  /-- `dmmeta.fdec` — an integer `Val` field is a fixed-point decimal (card `t5b`). -/
  | fdec
  /-- `dmmeta.numstr` — a `Smallstr` field holds a number (card `t5b`). -/
  | numstr
  /-- `dmmeta.substr` — a field is a part of a string field (card `t5b`). -/
  | substr
  /-- `dmmeta.falias` — an `Alias` field names another field of its ctype (card `t6a`). -/
  | falias
  /-- `dmmeta.fcmp` — a string field's comparison: case, version order (card `t6b`). -/
  | fcmp
  /-- `amcc.lru` — LRU recency/aging discipline over a doubly-linked `Llist` (card `lru`). -/
  | lru
  /-- `amcc.winmm` — sliding-window min/max monotonic queue over two `Llist`s (card `winmm`). -/
  | winmm
  /-- `amcc.wheel` — O(1) Stage-A timing wheel over a fixed `Inlary` of `Llist` slots (card `wheel`). -/
  | wheel
  /-- `amcc.rangemap` — disjoint half-open `[lo, hi)` interval map over an `Rbtree` (card `rangemap`). -/
  | rangemap
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The `deriving` handler registers `BEq` but not the lawfulness, and the
join compares tags with `==` while every fact about it is stated with `=`. -/
instance : LawfulBEq AttrTag where
  eq_of_beq {a b} h := by revert h; cases a <;> cases b <;> decide
  rfl {a} := by cases a <;> rfl

/-- The table's `dmmeta` name, for the record head and for error messages. -/
def AttrTag.name : AttrTag → String
  | inlary   => "inlary"
  | smallstr => "smallstr"
  | sortfld  => "sortfld"
  | thash    => "thash"
  | llist    => "llist"
  | tary     => "tary"
  | xref     => "xref"
  | ptrary   => "ptrary"
  | fbuf     => "fbuf"
  | cascdel  => "cascdel"
  | bitfld   => "bitfld"
  | charset  => "charset"
  | fbitset  => "fbitset"
  | pmaskfld => "pmaskfld"
  | fsort    => "fsort"
  | fdec     => "fdec"
  | numstr   => "numstr"
  | substr   => "substr"
  | falias   => "falias"   -- card `t6a`
  | fcmp     => "fcmp"   -- card `t6b`
  | lru      => "lru"   -- card `lru`
  | winmm    => "winmm"   -- card `winmm`
  | wheel    => "wheel"   -- card `wheel`
  | rangemap => "rangemap"   -- card `rangemap`

/-- `dmmeta.strtype` — how a `Smallstr` field's bytes encode its length.

`rpascal` stores the count out of band, in a `n_<field>` byte, and pads
nothing; `leftpad` and `rightpad` store no count and recover the length by
scanning off the pad character. That difference is why only `rpascal`'s
abstraction is injective — see `docs/DIVERGENCE.md` §3.7. -/
inductive Strtype where
  | rpascal
  | leftpad
  | rightpad
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Same gap as `AttrTag`'s. -/
instance : LawfulBEq Strtype where
  eq_of_beq {a b} h := by revert h; cases a <;> cases b <;> decide
  rfl {a} := by cases a <;> rfl

def Strtype.name : Strtype → String
  | rpascal => "rpascal" | leftpad => "leftpad" | rightpad => "rightpad"

def Strtype.all : List Strtype := [.rpascal, .leftpad, .rightpad]

def Strtype.ofName? (s : String) : Option Strtype :=
  Strtype.all.find? (fun t => t.name == s)

/-- One attribute record's payload, one constructor per table.

`pad` is kept as the **text** `amc` writes (`"'0'"`, `"' '"`) rather than as a
character: it is a C character literal in the ssim file, the round trip is
byte-for-byte, and nothing AMCC emits yet interprets it. `strict` likewise —
`docs/DIVERGENCE.md` §3.7 records what it actually guards, which is naming
conventions and not values. -/
inductive AttrData where
  | inlary   (min max : Nat)
  | smallstr (length : Nat) (strtype : Strtype) (pad : String) (strict : Bool)
  /-- The sort field, as a qualified `<ctype>.<field>` split in two. -/
  | sortfld  (ctype field : Ident)
  /-- The hash field, split, `unique:`, and `open:` (AMCC's open-addressing variant). -/
  | thash    (ctype field : Ident) (unique : Bool) (openAddr : Bool := false)
  | llist    (havetail havecount : Bool)
  | tary     (aliased : Bool)
  /-- `inscond:` as written (a condition on `row`), and `via:` — empty, or a
  qualified `<ctype>.<field>` naming the element's `Upptr` to the parent. -/
  | xref     (inscond : String) (via : String)
  /-- `unique:` and `heaplike:` (card `ptrary`). -/
  | ptrary   (unique heaplike : Bool)
  /-- `max:`, `fbuftype:`, `iotype:`, `insready:`, `inseof:` as written (card `fbuf`). -/
  | fbuf     (max : Nat) (fbuftype iotype insready inseof : String)
  /-- No payload (card `cascdel`). -/
  | cascdel
  /-- `offset:`, `width:`, and `srcfield:` split (card `tier3-small`). -/
  | bitfld   (offset width : Nat) (ctype field : Ident)
  /-- `expr:`, `charrange:` and `calc:` (card `tier4`). -/
  | charset  (expr : String) (charrange calcQ : Bool)
  /-- No payload (card `tier5-triage`). -/
  | fbitset
  /-- `filter_print:` (card `tier5-triage`). -/
  | pmaskfld (filterPrint : Bool)
  /-- `sorttype:` as written, and `sortfld:` split (card `t5c`). -/
  | fsort    (sorttype : String) (ctype field : Ident)
  /-- `nplace:` and `fixedfmt:` (card `t5b`). -/
  | fdec     (nplace : Nat) (fixedfmt : Bool)
  /-- `numtype:`, `base:` and `min_len:` (card `t5b`). -/
  | numstr   (numtype : Ident) (base minLen : Nat)
  /-- `expr:` (`algo::Pathcomp`'s steps) and `srcfield:` split (card `t5b`). -/
  | substr   (expr : String) (ctype field : Ident)
  /-- `srcfield:` split (card `t6a`). -/
  | falias   (ctype field : Ident)
  /-- `versionsort:` and `casesens:` (card `t6b`). -/
  | fcmp     (versionsort casesens : Bool)
  /-- `agefld:` (optional `<elem>.<field>`) and `max:` (optional `<owner>.<field>`) (card `lru`). -/
  | lru      (agefld maxfld : Option (Ident × Ident))
  /-- `monofld:` (`<owner>.<field>`), `valfld:` (`<elem>.<field>`), `op:` (`max`/`min`) (card `winmm`). -/
  | winmm    (monofld valfld : Ident × Ident) (isMax : Bool)
  /-- `listfld:` (`<slot>.<field>`), `duefld:` (`<timer>.<field>`), `nowfld:` and `cntfld:` (`<owner>.<field>`) (card `wheel`). -/
  | wheel    (listfld duefld nowfld cntfld : Ident × Ident)
  /-- `lofld:` and `hifld:` (`<elem>.<field>`) of a disjoint range map over an `Rbtree` (card `rangemap`). -/
  | rangemap (lofld hifld : Ident × Ident)
  deriving DecidableEq, Repr, Inhabited

def AttrData.tag : AttrData → AttrTag
  | .inlary ..   => .inlary
  | .smallstr .. => .smallstr
  | .sortfld ..  => .sortfld
  | .thash ..    => .thash
  | .llist ..    => .llist
  | .tary ..     => .tary
  | .xref ..     => .xref
  | .ptrary ..   => .ptrary
  | .fbuf ..     => .fbuf
  | .cascdel     => .cascdel
  | .bitfld ..   => .bitfld
  | .charset ..  => .charset
  | .fbitset     => .fbitset
  | .pmaskfld .. => .pmaskfld
  | .fsort ..    => .fsort
  | .fdec ..     => .fdec
  | .numstr ..   => .numstr
  | .substr ..   => .substr
  | .falias ..   => .falias   -- card `t6a`
  | .fcmp ..     => .fcmp   -- card `t6b`
  | .lru ..      => .lru   -- card `lru`
  | .winmm ..    => .winmm   -- card `winmm`
  | .wheel ..    => .wheel   -- card `wheel`
  | .rangemap .. => .rangemap   -- card `rangemap`

/-- One attribute record: which field it is about, and its payload. -/
structure Attr where
  ctype : Ident
  field : Ident
  data  : AttrData
  /-- `comment:`, carried for the round trip. -/
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- **Which attribute record a reftype requires**, if any. This is the whole
requirement table; `checkAttr` turns it into the named error. -/
def Reftype.needsAttr : Reftype → Option AttrTag
  | .Inlary   => some .inlary
  | .Smallstr => some .smallstr
  | .Atree    => some .sortfld
  | .Rbtree   => some .sortfld
  | .Bheap    => some .sortfld
  | .Thash    => some .thash
  | .Ptrary   => some .ptrary
  -- card `fbuf`
  | .Fbuf     => some .fbuf
  -- card `tier3-small`
  | .Bitfld   => some .bitfld
  -- card `tier4`
  | .Charset  => some .charset
  -- card `t6a`
  | .Alias    => some .falias
  | _         => none

/-- card `t5c`: a `dmmeta.ccmp` record — `ctype` gets `Cmp` and `Eq`; with
`order:Y` also `Lt` and `Update`, with `minmax:Y` also `Min`, `Max`,
`UpdateMin`, `UpdateMax`. `genop:` and `comment:` are carried for the round
trip; `extrn:Y` is rejected by the reader. -/
structure Ccmp where
  ctype : Ident
  genop : Bool := true
  order : Bool := false
  minmax : Bool := false
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited, BEq

/-- card `t5a`: one `dmmeta.fconst` record, `fconst:<ctype>.<field>/<name>
value:<n>`: a name for a value of the field. -/
structure Fconst where
  ctype : Ident
  field : Ident
  name  : String
  value : Nat
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited, BEq

/-- card `t6c`: a `dmmeta.lenfld` record: the field holding a message's
length, `length = field * scale - extra` (`amc`'s `LengthExpr`). -/
structure Lenfld where
  ctype : Ident
  field : Ident
  extra : Int := 0
  scale : Nat := 1
  deriving DecidableEq, Repr, Inhabited, BEq

/-- card `t6c`: a `dmmeta.ckafka` record: the ctype gets `KafkaEncode` and
`KafkaDecode`; versions as written (`"0-3"`, `"2+"`, `""`). -/
structure Ckafka where
  ctype : Ident
  kind : String
  root : String := ""
  valid : String := ""
  flexible : String := ""
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited, BEq

/-- card `t6c`: a `dmmeta.fkafka` record: a field on the wire, from the
versions it names. -/
structure Fkafka where
  ctype : Ident
  field : Ident
  versions : String := ""
  nullable : String := ""
  tagged : String := ""
  tag : Nat := 0
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The ctypes of one schema, **in declaration order**. Order is meaningful:
a layout-carrying field may only name a ctype declared earlier. -/
structure Db where
  ctypes : List Ctype
  /-- The per-field attribute records, in file order. -/
  attrs  : List Attr := []
  /-- The database ctype, if there is one: `amc`'s `FDb`, the single global
  whose fields are the pools and the indexes. -/
  root   : Option Ident := none
  /-- The ctypes with a `dmmeta.cfmt cfmt:<ctype>.String printfmt:Tuple
  read:Y print:Y` record: read from and printed as one ssim line (card
  `ssim-read`). -/
  cfmts  : List Ident := []
  /-- card `t5c`: the `dmmeta.ccmp` records, in file order. -/
  ccmps  : List Ccmp := []
  /-- card `t5c`: the ctypes with a `dmmeta.chash` record (`hashtype:` other
  than `Extern`): they get `Hash`. -/
  chashes : List Ident := []
  /-- The `dmmeta.fconst` records, in file order (card `t5a`). -/
  fconsts : List Fconst := []
  /-- card `t6a`: each non-zero `dmmeta.field dflt:` of a scalar `Val`, as
  (ctype, field, value; `true` is `1`), in file order. A ctype with one gets
  `Init` (`Gen/Init.lean`). -/
  dflts : List (Ident × Ident × Nat) := []
  /-- card `t6c`: the `dmmeta.lenfld`, `dmmeta.ckafka`, `dmmeta.fkafka`
  records, in file order. -/
  lenflds : List Lenfld := []
  ckafkas : List Ckafka := []
  fkafkas : List Fkafka := []
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Db

def find? (d : Db) (n : Ident) : Option Ctype :=
  d.ctypes.find? (fun c => c.name == n)

def names (d : Db) : List Ident := d.ctypes.map Ctype.name

/-- A `find?` hit names what was asked for. Small, but every lowering proof
needs it: `fieldTy` builds `.strct ac.name` and the obligations are about
`f.arg`. -/
theorem find?_name {d : Db} {n : Ident} {c : Ctype} (h : d.find? n = some c) :
    c.name = n := by
  simp only [find?] at h
  have := List.find?_some h
  simpa using this

/-- **A ctype in a duplicate-free `Db` is what `find?` finds.** The converse of
`find?_name`, and the one that needs distinctness: `find?` returns the *first*
match, so without it a later ctype of the same name would be invisible. -/
theorem find?_of_mem_pairwise : ∀ (l : List Ctype),
    (l.map Ctype.name).Pairwise (· ≠ ·) → ∀ c ∈ l,
      l.find? (fun x => x.name == c.name) = some c
  | [], _, c, hc => absurd hc (by simp)
  | a :: l, hp, c, hc => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp [List.find?]
    · have hne : a.name ≠ c.name := hp.1 c.name (List.mem_map_of_mem hc')
      simp only [List.find?, beq_eq_false_iff_ne.mpr hne]
      exact find?_of_mem_pairwise l hp.2 c hc'

/-! ### The join, and the typed views over it -/

/-- **The join.** One field's record from one attribute table. The tag is part
of the key, so two tables may both carry a record for the same field — which
is what `bitfld` over a `Val` field will need. -/
def attr? (d : Db) (tag : AttrTag) (owner f : Ident) : Option AttrData :=
  (d.attrs.find? (fun a =>
    a.ctype == owner && a.field == f && a.data.tag == tag)).map Attr.data

/-- A `Thash` field is open-addressed (`dmmeta.thash … open:Y`). -/
def thashOpen (d : Db) (owner f : Ident) : Bool :=
  match d.attr? .thash owner f with
  | some (.thash _ _ _ o) => o
  | _ => false

/-- Whether a `Thash` is `unique:Y` (card `thash-nonunique`: `unique:N`). -/
def thashUnique (d : Db) (owner f : Ident) : Bool :=
  match d.attr? .thash owner f with
  | some (.thash _ _ u _) => u
  | _ => true

/-- Whether a `Ptrary` is `unique:Y` (card `ptrary`). -/
def ptraryUnique (d : Db) (owner f : Ident) : Bool :=
  match d.attr? .ptrary owner f with
  | some (.ptrary u _) => u
  | _ => true

/-- Whether a `Ptrary` is heap-like (card `ptrary-rest`). -/
def ptraryHeap (d : Db) (owner f : Ident) : Bool :=
  match d.attr? .ptrary owner f with
  | some (.ptrary _ h) => h
  | _ => false
/-- A `Fbuf` field's capacity and kind (card `fbuf`). -/
def fbuf? (d : Db) (owner f : Ident) : Option (Nat × String) :=
  match d.attr? .fbuf owner f with
  | some (.fbuf n ty _ _ _) => some (n, ty)
  | _ => none

/-! ### card `cascdel` -/

/-- Whether an index has a `dmmeta.cascdel` record. -/
def cascdelQ (d : Db) (owner f : Ident) : Bool := (d.attr? .cascdel owner f).isSome

/-- card `tier3-small`: a `Bitfld`'s offset, width and source field. -/
def bitfld? (d : Db) (owner f : Ident) : Option (Nat × Nat × Ident) :=
  match d.attr? .bitfld owner f with
  | some (.bitfld off w _ x) => some (off, w, x)
  | _ => none

/-! ### card `tier5-triage`: `Bitset`, `Pmask` -/

/-- Whether a field is a presence mask. -/
def pmaskQ (d : Db) (owner f : Ident) : Bool := (d.attr? .pmaskfld owner f).isSome

/-- Whether a field is a bit set: an `fbitset` record, or a presence mask
(`amc` gives a mask one). -/
def bitsetQ (d : Db) (owner f : Ident) : Bool := (d.attr? .fbitset owner f).isSome || d.pmaskQ owner f

/-- The members of `owner`'s presence masks, in declaration order: every
field but a `Base` and the masks themselves (`amc`'s `InPmaskQ`; AMCC has no
length or type fields). Member `k` owns bit `k`. -/
def pmaskMembers (d : Db) (owner : Ident) : List Ident :=
  match d.find? owner with
  | none => []
  | some c => (c.fields.filter (fun x => x.reftype != .Base && !d.pmaskQ owner x.name)).map (·.name)

/-- The pool a cascading delete gives element `e`'s rows back to: the first
`Tpool` of `e` on the root (`amc`'s `FirstInst`, among the pools AMCC has). -/
def cascdelPool? (d : Db) (e : Ident) : Option Ident :=
  match d.root with
  | none => none
  | some r => ((d.find? r).bind (fun c => c.fields.find? (fun x => x.reftype == .Tpool && x.arg == e))).map (·.name)

/-- Whether an index is one of its element's xrefs that `Unxref` reaches: it
has a `dmmeta.xref` record, and is under the root or has a `via`. -/
def xrefReaches (d : Db) (owner f : Ident) : Bool :=
  match d.attr? .xref owner f with
  | some (.xref _ via) => d.root == some owner || !via.isEmpty
  | _ => false

/-- A joined record belongs to the table it was asked for. Needed wherever a
view has to rule out the wrong payload. -/
theorem attr?_tag {d : Db} {tag : AttrTag} {owner f : Ident} {a : AttrData}
    (h : d.attr? tag owner f = some a) : a.tag = tag := by
  simp only [attr?, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, ha⟩ := h
  have := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [← ha]; exact this.2

/-- The declared bound on one `Inlary` field. -/
def inlaryMax? (d : Db) (owner f : Ident) : Option Nat :=
  match d.attr? .inlary owner f with
  | some (.inlary _ n) => some n
  | _                  => none

/-- The declared shape of one `Smallstr` field. -/
def smallstr? (d : Db) (owner f : Ident) :
    Option (Nat × Strtype × String × Bool) :=
  match d.attr? .smallstr owner f with
  | some (.smallstr n st pad strict) => some (n, st, pad, strict)
  | _                                => none

/-- **A joined `inlary` record always yields a bound.** The tag is part of the
key, so the payload cannot be a `smallstr`; the `_ => none` arm of
`inlaryMax?` is unreachable and this is what says so. -/
theorem inlaryMax?_of_attr? {d : Db} {owner f : Ident} {a : AttrData}
    (h : d.attr? .inlary owner f = some a) :
    ∃ m n, a = .inlary m n ∧ d.inlaryMax? owner f = some n := by
  have ht := attr?_tag h
  cases a with
  | inlary m n => exact ⟨m, n, rfl, by simp [inlaryMax?, h]⟩
  | _ => exact absurd ht (by simp [AttrData.tag])

end Db

/-! ## Builtins

`u8`, `u32`, `u64` and `bool` are ctypes, declared first so that every user
ctype may name them. `char` is `u8`'s alias, because `dmmeta.field` writes
`arg:char` for every `Smallstr` and `amc` emits `u8` for it — the schema's
spelling and the emitted type differ, and this is where they meet. -/

def builtins : List Ctype :=
  [ { name := "u8",   scalar := some .u8 }
  , { name := "char", scalar := some .u8 }
  , { name := "u32",  scalar := some .u32 }
  , { name := "u64",  scalar := some .u64 }
  , { name := "bool", scalar := some .bool }
  -- card `ssim-read`: a signed 64-bit value, stored as its two's complement
  -- `u64` (CSubset has no signed type); read and printed as signed
  , { name := "i64",  scalar := some .u64 } ]

/-- A `Db` with the builtins prepended, which is what the checker and the
lowering both work against. -/
def Db.withBuiltins (d : Db) : Db :=
  { d with ctypes := builtins ++ d.ctypes }

/-! ## Lowering to the C subset

What a field becomes in the generated struct. `none` where the reftype has no
inline representation of its own — an xref lives in the *database* ctype, not
in the row. -/

def cKeywords : List String :=
  [ "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline",
    "int", "long", "register", "restrict", "return", "short", "signed",
    "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned",
    "void", "volatile", "while", "_Bool", "bool", "true", "false", "NULL",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t" ]

/-! ## Mangling a qualified name into a C identifier

`dmmeta` names are namespace-qualified — `abt.FArch`, `dmmeta.Ctype` — and a
dot is not a C identifier character. `docs/CONFORMANCE.md` measured this as
gating **4518 of 5659 real fields and 1381 of 1420 real ctypes**, eleven times
the largest missing reftype, so it is not an edge case: without a mapping the
whole corpus is unreachable for a reason that has nothing to do with data
structures.

The mapping is `amc`'s own, transcribed from `amc::strptr_PrintCppIdent`
(`cpp/amc/main.cpp`), in its order:

1. an empty name, or one starting with a digit, gets a leading `_`;
2. if the result is a keyword, a trailing `_` (`amc` masks C++ keywords; we
   mask C's, since that is what we emit);
3. `+` becomes `P`, `'` becomes `A`, `"` becomes `Q`, and
   `/ . - < > ! @ # $ % ^ & * ( ) : ;` space `| [ ] { }` all become `_`.

## It is deliberately not injective

`a.b_c` and `a_b.c` both mangle to `a_b_c`, and across 1420 real ctypes that
will actually happen. The response is **not** a cleverer encoding: it is to
let the collision reach the checker that already exists. `check` below gains
one clause on mangled ctype names, and `qualName` — which every generated
symbol is built from — mangles both halves, so the `dups (qualNames …)` clause
landed in 47ecf60 catches field-level collisions unchanged. A dumb mapping
plus a checker that already works beats an injective encoding nobody can read
in the generated C. -/

/-- `amc`'s character substitution. Characters outside the table pass through,
which is what lets `isCIdent` reject the ones no mapping can rescue. -/
def transChar (c : Char) : Char :=
  if c == '+' then 'P'
  else if c == '\'' then 'A'
  else if c == '"' then 'Q'
  else if "/.-<>!@#$%^&*():; |[]{}".toList.contains c then '_'
  else c

/-- The C identifier a schema name is emitted as. -/
def mangle (n : String) : String :=
  let lead : String :=
    match n.toList with
    | []     => "_"
    | c :: _ => if c.isDigit then "_" else ""
  let s := lead ++ n
  let s := if cKeywords.contains s then s ++ "_" else s
  String.ofList (s.toList.map transChar)

/-- The storage type of a field, resolved against the db. `owner` is the ctype
the field belongs to, needed because an `Inlary`'s bound is keyed by both. -/
def fieldTy (d : Db) (owner : Ident) (f : Field) : Option CSubset.Ty := do
  let c ← d.find? f.arg
  let base : CSubset.Ty :=
    match c.scalar with
    | some t => .scalar t
    | none   => .strct (mangle c.name)
  match f.reftype with
  | .Val | .Base  => some base
  -- A key at scalar argument is the key itself; at record argument it is a
  -- reference to that record.
  | .Pkey         => if c.scalar.isSome then some base else some (.ptr base)
  | .Upptr | .Ptr => some (.ptr base)
  -- The bounded inline array: `<arg> f[max];` inside the owning struct. This
  -- is the fixed-capacity case, now one storage choice among many rather than
  -- the shape of the whole model.
  | .Inlary       => (d.inlaryMax? owner f.name).map (fun n => .arr base n)
  -- The inline string. `amc` sizes the array `N` for the padded shapes and
  -- `N + 1` for `rpascal` ("extra 1 byte is required by rpascal",
  -- `cpp/amc/smallstr.cpp`). The element type is `u8` whatever the schema
  -- writes for `arg` — `dmmeta` writes `char` — because that is what `amc`
  -- emits. The `rpascal` count byte is not here: it is the template's state,
  -- added to the lowered struct the way `Llist` adds its links.
  | .Smallstr     =>
    (d.smallstr? owner f.name).map (fun sh =>
      .arr (.scalar .u8) (match sh.2.1 with | .rpascal => sh.1 + 1 | _ => sh.1))
  | _             => none

/-- The struct a record ctype lowers to: its inline fields, in order. -/
def structOf (d : Db) (c : Ctype) : CSubset.StructDef where
  name   := mangle c.name
  fields := c.fields.filterMap
              (fun f => (fieldTy d c.name f).map (fun t => (mangle f.name, t)))

/-! ## Lowering a whole `Db`

The layout half of code generation: every record ctype becomes a struct, and
the database ctype — if there is one — becomes the single global that holds
the pools, exactly as `amc` emits one `_db`. -/

/-- Every record ctype, as a struct, in declaration order. Builtins drop out
because they are scalars. -/
def genStructs (d : Db) : List CSubset.StructDef :=
  let full := d.withBuiltins
  full.ctypes.filterMap
    (fun c => if c.scalar.isSome then none else some (structOf full c))

/-- The single database instance, if a root ctype is declared. -/
def genGlobals (d : Db) : List CSubset.GlobalDef :=
  match d.root with
  | none   => []
  | some r => [{ name := "g_" ++ mangle r, ty := .strct (mangle r) }]

/-- The generated translation unit's **layout**: structs and storage, no
functions yet. -/
def genLayout (d : Db) : CSubset.Program where
  structs := genStructs d
  globals := genGlobals d
  funs    := []

/-! ## The checker

Same shape as `CSubset.Wf.check` and `Schema.check`: a list of violations, so
that a generator gets "which rule, where" rather than a bare `false`. -/

def isCIdent (s : String) : Bool :=
  match s.toList with
  | []      => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')
               && !cKeywords.contains s

/-- The field-name suffixes a template appends to a struct the layout pass
already emits: `Llist`'s links and flag, `Thash`'s bucket array, `Pool`'s free
list, and the count both structures keep.

A *blanket* reservation — reject any field ending in one of these — was tried
first and is wrong: this file's own `child_row.zd_next` is a legitimate
`Llist` field, and the corpus has `c_next`, `line_n` and `prev_head`. The
collision only exists when the stripped prefix is **itself a declared field
name**, because that is the only way a template generates the colliding name.
`clashesGenerated` below is that narrower test. -/
def genSuffixes : List String :=
  [ "_next", "_prev", "_inlist", "_inhash", "_buckets", "_head", "_tail", "_n"
  , "_freenext", "_freehead" ]

/-- Strip a suffix, if it is one. Reversed, so the suffix test is a **prefix**
test — the same trick `Templates.NameWf.append_ne_rev` uses, and for the same
reason: `List.isPrefixOf` is structural and reduces, where a suffix test needs
length arithmetic. -/
def dropSuffix (sfx n : List Char) : Option (List Char) :=
  if sfx.reverse.isPrefixOf n.reverse then some (n.take (n.length - sfx.length))
  else none

/-- The prefixes a template puts *in front* of a field's C name. `amc` names
an `rpascal` smallstr's count byte `n_$name`, so this is the mirror of
`genSuffixes` and needs the mirror test. -/
def genPrefixes : List String := ["n_"]

/-- Strip a prefix, if it is one. -/
def dropPrefix (pfx n : List Char) : Option (List Char) :=
  if pfx.isPrefixOf n then some (n.drop pfx.length) else none

/-- **Would a template generate this name?** `n` collides when stripping a
generated suffix — or prefix — leaves a name that is itself declared:
`zdl_todo_next` against a field `zdl_todo`, `n_ch` against a field `ch`. A
field merely *ending* in `_next` or *starting* with `n_` is fine, which is why
the test is not the blanket one. -/
def clashesGenerated (names : List Ident) (n : Ident) : Bool :=
  genSuffixes.any (fun sfx =>
    match dropSuffix sfx.toList n.toList with
    | none     => false
    | some pre => names.contains (String.ofList pre))
  || genPrefixes.any (fun pfx =>
    match dropPrefix pfx.toList n.toList with
    | none      => false
    | some rest => names.contains (String.ofList rest))

/-- Reserved for the generator's own locals. -/
def isReservedName (n : Ident) : Bool := n.toList.head? == some '_'

def dups (xs : List Ident) : List Ident :=
  (xs.filter (fun x => 1 < xs.countP (fun y => y == x))).eraseDups

/-! ### card `tier4`: `dmmeta.charset` -/

/-- **The runs of characters a charset expression names**, as inclusive
`(lo, hi)` pairs of character codes, in the order written. With
`charrange:Y` it is `algo::Charset_ReadStrptrMaybe`'s reading: `\c` is `c`;
`a-b` with a character after the dash is the run from `a` to `b` (`none`
if `b < a`, `amc`'s "Invalid char range"); a trailing `\` is nothing; any
other character is itself.
With `charrange:N` (`Charset_ReadStrptrPlain`) every character is itself. -/
def charsetRuns : List Char → Bool → Option (List (Nat × Nat))
  | [], _ => some []
  | c :: cs, false => (charsetRuns cs false).map ((c.toNat, c.toNat) :: ·)
  | '\\' :: c :: cs, true => (charsetRuns cs true).map ((c.toNat, c.toNat) :: ·)
  | ['\\'], true => some []
  | a :: '-' :: b :: cs, true =>
    if b.toNat < a.toNat then none else (charsetRuns cs true).map ((a.toNat, b.toNat) :: ·)
  | c :: cs, true => (charsetRuns cs true).map ((c.toNat, c.toNat) :: ·)

/-- **Is one attribute record's payload usable?** One arm per table. The
join, the requirement and the missing-record error are `checkAttr`'s and are
shared; only this is per-table.

The `Inlary` bound becomes a C array size, and the subset's obligation 3 rules
out a zero-length array and one past the `u32` range. That arm was originally
only an `isNone` test, which let a schema with `max:0` pass `Dmmeta.check` and
then be *rejected* by `CSubset.Wf.check` — the front end running ahead of the
back end, and the reason `Layout.layoutWellFormed` could not be proved as
stated. See `PROGRESS.md` under Decisions.

The `rpascal` ceiling of 255 is `amc`'s own: `cpp/amc/smallstr.cpp` reports
`smallstr.toobig` above it, because the count is stored in one byte. -/
def checkAttrData (owner fname : Ident) : AttrData → List String
  | .inlary _ n =>
      if 0 < n && n < CSubset.Wf.u32Bound then []
      else [s!"{owner}.{fname}: Inlary bound {n} is not a legal array size"]
  | .smallstr n st _ _ =>
      (if 0 < n && n < CSubset.Wf.u32Bound then []
       else [s!"{owner}.{fname}: smallstr length {n} is not a legal array size"])
      ++ (if st == .rpascal && 255 < n then
            [s!"{owner}.{fname}: rpascal smallstr length {n} exceeds 255"]
          else [])
  -- The records that name other fields are checked against the schema by
  -- `checkRecords`, which has the whole `Db`.
  | .sortfld .. | .thash .. | .llist .. | .tary .. | .xref .. | .ptrary .. => []
  -- card `fbuf`: the buffer is `max` bytes inline, and `end + n` must not wrap
  | .fbuf n ty _ _ _ =>
      (if 0 < n && n < CSubset.Wf.u32Bound then []
       else [s!"{owner}.{fname}: Fbuf max {n} is not a legal buffer size"])
      ++ (if ty == "Bytebuf" || ty == "Linebuf" then []
          else [s!"{owner}.{fname}: fbuftype {ty} is not generated (Bytebuf, Linebuf)"])
  -- card `cascdel`: checked against the schema by `checkRecords`
  | .cascdel => []
  -- card `tier3-small`: the run's place in its source, by `checkRecords`
  | .bitfld _ w _ _ => if 0 < w then [] else [s!"{owner}.{fname}: bitfld width 0"]
  -- card `tier4`: the expression reads (`charsetRuns`), every character a byte
  | .charset e r _ =>
      match charsetRuns e.toList r with
      | none => [s!"{owner}.{fname}: charset expr has a range whose end is below its start"]
      | some rs =>
        if rs.all (fun (_, hi) => hi < 128) then []
        else [s!"{owner}.{fname}: charset expr has a character past 127 (amc reads them as signed)"]
  -- card `tier5-triage`: the word, the members and `filter_print`, by `checkRecords`
  | .fbitset | .pmaskfld _ => []
  -- card `t5c`: the sort type here, the field by `checkRecords`
  | .fsort ty _ _ =>
      if ty == "InsertionSort" || ty == "HeapSort" || ty == "QuickSort" then []
      else [s!"{owner}.{fname}: fsort sorttype {ty} is not InsertionSort, HeapSort or QuickSort"]
  -- card `t5b`: checked against the schema by `checkRecords`
  | .fdec .. | .numstr .. | .substr .. => []
  -- card `t6a`: the source by `checkRecords`
  | .falias .. => []
  -- card `t6b`: byte order, with or without case; version order is not generated
  | .fcmp vs _ =>
      if vs then [s!"{owner}.{fname}: fcmp versionsort:Y (digits compared as numbers) is not generated"] else []
  -- cards `lru`, `winmm`, `wheel`, `rangemap`: checked against the schema by `checkRecords`
  | .lru .. | .winmm .. | .wheel .. | .rangemap .. => []

/-- **A field that claims a reftype whose attribute record is missing is a
named error** — for every table at once, from `Reftype.needsAttr`.

This is the clause the join exists for. Before it there was one bespoke test
for `Inlary`, and each of `Smallstr`, `Bitfld`, `Charset`, `lenfld`, `substr`
and `fconst` would have added another. -/
def checkAttr (d : Db) (owner : Ident) (f : Field) : List String :=
  match f.reftype.needsAttr with
  | none     => []
  | some tag =>
    match d.attr? tag owner f.name with
    | none   =>
      [s!"{owner}.{f.name}: {f.reftype.name} needs a dmmeta.{tag.name} record"]
    | some a => checkAttrData owner f.name a

/-- **The `Inlary` facts, back out of the generic clause.** `Layout` and every
template's well-formedness proof consume exactly this shape, and consumed it
from the bespoke clause before the join existed — so it is stated once here
rather than re-derived at each use.

checked by: `lake build` -/
theorem inlary_facts_of_checkAttr {d : Db} {owner : Ident} {f : Field}
    (hr : f.reftype = .Inlary) (h : checkAttr d owner f = []) :
    ∃ n, d.inlaryMax? owner f.name = some n ∧ 0 < n ∧ n < CSubset.Wf.u32Bound := by
  simp only [checkAttr, hr, Reftype.needsAttr] at h
  cases ha : d.attr? .inlary owner f.name with
  | none => rw [ha] at h; simp at h
  | some a =>
    obtain ⟨_, n, rfl, hn⟩ := Db.inlaryMax?_of_attr? ha
    refine ⟨n, hn, ?_⟩
    rw [ha] at h
    simp only [checkAttrData] at h
    by_cases hb : (0 < n && n < CSubset.Wf.u32Bound) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb
    · simp [hb] at h

/-- The `smallstr` companion of `inlaryMax?_of_attr?`. -/
theorem smallstr?_of_attr? {d : Db} {owner f : Ident} {a : AttrData}
    (h : d.attr? .smallstr owner f = some a) :
    ∃ n st pad strict, a = .smallstr n st pad strict
      ∧ d.smallstr? owner f = some (n, st, pad, strict) := by
  have ht := Db.attr?_tag h
  cases a with
  | smallstr n st pad strict =>
    exact ⟨n, st, pad, strict, rfl, by simp [Db.smallstr?, h]⟩
  | _ => exact absurd ht (by simp [AttrData.tag])

/-- **The `Smallstr` facts, back out of the generic clause**, in the shape the
layout obligation wants: the *array size* `fieldTy` builds is a legal C array
size. It is `N` for a padded string and `N + 1` for `rpascal`, and the
`rpascal` case needs `amc`'s own 255 ceiling and not merely the `u32` bound —
without it `N + 1` could be `u32Bound` exactly.

checked by: `lake build` -/
theorem smallstr_facts_of_checkAttr {d : Db} {owner : Ident} {f : Field}
    (hr : f.reftype = .Smallstr) (h : checkAttr d owner f = []) :
    ∃ n st pad strict, d.smallstr? owner f.name = some (n, st, pad, strict)
      ∧ 0 < (match st with | .rpascal => n + 1 | _ => n)
      ∧ (match st with | .rpascal => n + 1 | _ => n) < CSubset.Wf.u32Bound := by
  simp only [checkAttr, hr, Reftype.needsAttr] at h
  cases ha : d.attr? .smallstr owner f.name with
  | none => rw [ha] at h; simp at h
  | some a =>
    obtain ⟨n, st, pad, strict, rfl, hview⟩ := smallstr?_of_attr? ha
    refine ⟨n, st, pad, strict, hview, ?_⟩
    rw [ha] at h
    simp only [checkAttrData, List.append_eq_nil_iff] at h
    obtain ⟨hsz, hbig⟩ := h
    have hn : 0 < n ∧ n < CSubset.Wf.u32Bound := by
      by_cases hb : (0 < n && n < CSubset.Wf.u32Bound) = true
      · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      · simp [hb] at hsz
    cases st with
    | rpascal =>
      have h255 : ¬ (255 < n) := by
        by_cases hb : 255 < n
        · simp [hb] at hbig
        · exact hb
      exact ⟨Nat.succ_pos n, by simp only [CSubset.Wf.u32Bound]; omega⟩
    | leftpad  => exact hn
    | rightpad => exact hn

/-- Check one field against the ctypes declared **before** its owner. -/
def checkField (d : Db) (earlier : List Ident) (owner : Ident) (f : Field) :
    List String :=
  (if isCIdent (mangle f.name) then []
   else [s!"{owner}.{f.name}: does not mangle to a legal C identifier"])
  ++ (if isReservedName (mangle f.name) then
        [s!"{owner}.{f.name}: leading underscore is reserved for generated locals"]
      else [])
  ++ (match d.find? f.arg with
      | none => [s!"{owner}.{f.name}: unknown ctype {f.arg}"]
      | some c =>
        -- A layout-carrying field embeds its argument, so the argument's
        -- layout must already be known. A pointer, pool or index field needs
        -- only the name, which is what lets a ctype refer to itself.
        (if f.reftype.layoutDep && !earlier.contains f.arg then
           [s!"{owner}.{f.name}: {f.arg} is not declared earlier, and {f.reftype.name} needs its layout"]
         else [])
        ++ (if f.reftype == .Val && c.scalar.isNone && c.fields.isEmpty then
              [s!"{owner}.{f.name}: {f.arg} has no fields"]
            else [])
        -- A pointer or an index needs something to point at. See
        -- `Reftype.needsRecordArg`: without this, an `Upptr` at `u64` was
        -- accepted here and rejected by the C-subset checker.
        ++ (if f.reftype.needsRecordArg && c.scalar.isSome then
              [s!"{owner}.{f.name}: {f.reftype.name} needs a record, and {f.arg} is a machine scalar"]
            else [])
        ++ checkAttr d owner f)

def checkCtype (d : Db) (earlier : List Ident) (c : Ctype) : List String :=
  -- Builtin ctypes are named after the machine types they denote (`bool` is a
  -- ctype in `dmmeta` too), so the C-identifier rule applies to user ctypes,
  -- which are the ones that become emitted struct names.
  (if c.scalar.isSome || isCIdent (mangle c.name) then []
   else [s!"ctype {c.name}: does not mangle to a legal C identifier"])
  ++ (dups (c.fields.map Field.name)).map
       (fun n => s!"{c.name}: duplicate field {n}")
  ++ (match c.fields.filter (fun f => f.reftype == .Base) with
      | [] | [_] => []
      | _        => [s!"{c.name}: more than one Base field"])
  ++ (if c.scalar.isSome && !c.fields.isEmpty then
        [s!"{c.name}: a builtin scalar ctype may not have fields"]
      else [])
  ++ c.fields.flatMap (checkField d earlier c.name)

/-! ## `inscond`

`amc` takes `dmmeta.xref.inscond` as a C++ expression over `row` and pastes it
into the generated code. AMCC has to give it a meaning in the semantics, so it
reads a small language instead — the forms the conditions actually take:
`true`, `false`, `row.f` for a `bool` field, `row.f == n` and `row.f != n`
for a scalar one, `!`, `&&`, `||` and parentheses. Anything else is a named
rejection (`docs/DIVERGENCE.md`). -/

/-- A parsed `inscond`. -/
inductive Cond where
  | tt
  | ff
  /-- `row.f`, a `bool` field. -/
  | fld (f : Ident)
  /-- `row.f == n` (`ne = false`) or `row.f != n` (`ne = true`). -/
  | cmp (f : Ident) (ne : Bool) (n : Nat)
  | not (c : Cond)
  | and (a b : Cond)
  | or  (a b : Cond)
  deriving DecidableEq, Repr, Inhabited

namespace Cond

/-- Tokens: identifiers (with dots), numbers, and the operators. -/
inductive Tok where
  | word (s : String)
  | num (n : Nat)
  | op (s : String)
  deriving DecidableEq, Repr, Inhabited

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

def digits? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldl (fun acc c => acc.bind (fun n => if c.isDigit then some (10 * n + (c.toNat - 48)) else none)) (some 0)

/-- Lexing with fuel: each step consumes at least one character. -/
def lexAux : Nat → List Char → Except String (List Tok)
  | 0, _ => .error "inscond too long"
  | _, [] => .ok []
  | k + 1, c :: cs =>
    if c == ' ' || c == '\t' then lexAux k cs
    else if c.isDigit then
      match digits? ((c :: cs).takeWhile Char.isDigit) with
      | some n => do .ok (.num n :: (← lexAux k ((c :: cs).dropWhile Char.isDigit)))
      | none   => .error "bad number"
    else if isWordChar c then
      do .ok (.word (String.ofList ((c :: cs).takeWhile isWordChar))
        :: (← lexAux k ((c :: cs).dropWhile isWordChar)))
    else match c, cs with
      | '=', '=' :: r => do .ok (.op "==" :: (← lexAux k r))
      | '!', '=' :: r => do .ok (.op "!=" :: (← lexAux k r))
      | '&', '&' :: r => do .ok (.op "&&" :: (← lexAux k r))
      | '|', '|' :: r => do .ok (.op "||" :: (← lexAux k r))
      | '!', r => do .ok (.op "!" :: (← lexAux k r))
      | '(', r => do .ok (.op "(" :: (← lexAux k r))
      | ')', r => do .ok (.op ")" :: (← lexAux k r))
      | _, _ => .error s!"unexpected character {c}"

def lex (cs : List Char) : Except String (List Tok) := lexAux (cs.length + 1) cs

/-- `row.<f>` -/
def rowField? (w : String) : Option Ident :=
  match w.toList with
  | 'r' :: 'o' :: 'w' :: '.' :: f => if f.isEmpty || f.contains '.' then none else some (String.ofList f)
  | _ => none

/-- Recursive descent with fuel (the token count bounds the depth). -/
def parseOr : Nat → List Tok → Except String (Cond × List Tok)
  | 0, _ => .error "inscond too deep"
  | k + 1, ts => do
    let (a, ts) ← parseAnd k ts
    match ts with
    | .op "||" :: ts => do let (b, ts) ← parseOr k ts; .ok (.or a b, ts)
    | _ => .ok (a, ts)
where
  parseAnd : Nat → List Tok → Except String (Cond × List Tok)
    | 0, _ => .error "inscond too deep"
    | k + 1, ts => do
      let (a, ts) ← parseUn k ts
      match ts with
      | .op "&&" :: ts => do let (b, ts) ← parseAnd k ts; .ok (.and a b, ts)
      | _ => .ok (a, ts)
  parseUn : Nat → List Tok → Except String (Cond × List Tok)
    | 0, _ => .error "inscond too deep"
    | k + 1, ts =>
      match ts with
      | .op "!" :: ts => do let (a, ts) ← parseUn k ts; .ok (.not a, ts)
      | .op "(" :: ts => do
        let (a, ts) ← parseOr k ts
        match ts with
        | .op ")" :: ts => .ok (a, ts)
        | _ => .error "expected )"
      | .word "true" :: ts => .ok (.tt, ts)
      | .word "false" :: ts => .ok (.ff, ts)
      | .word w :: .op "==" :: .num n :: ts =>
        match rowField? w with
        | some f => .ok (.cmp f false n, ts)
        | none => .error s!"{w}: expected row.<field>"
      | .word w :: .op "!=" :: .num n :: ts =>
        match rowField? w with
        | some f => .ok (.cmp f true n, ts)
        | none => .error s!"{w}: expected row.<field>"
      | .word w :: ts =>
        match rowField? w with
        | some f => .ok (.fld f, ts)
        | none => .error s!"{w}: expected row.<field>"
      | _ => .error "expected a condition"

/-- Parse an `inscond`. -/
def parse (s : String) : Except String Cond := do
  let ts ← lex s.toList
  let (c, rest) ← parseOr (2 * ts.length + 2) ts
  if rest.isEmpty then .ok c else .error "trailing tokens"

/-- The fields a condition reads, with whether it reads them as `bool`. -/
def fields : Cond → List (Ident × Bool)
  | .tt | .ff => []
  | .fld f => [(f, true)]
  | .cmp f _ _ => [(f, false)]
  | .not c => c.fields
  | .and a b | .or a b => a.fields ++ b.fields

end Cond

/-! ## Records that name other fields

`sortfld`, `thash` and `xref` name fields of the element ctype; `llist`
says which parts of a list are kept; `inlary` carries a minimum. They are
checked against the whole schema here, and so is that each record is about a
field of the reftype it describes. -/

/-- The field a qualified name names, if the ctype has it. -/
def Db.field? (d : Db) (ctype f : Ident) : Option Field := do
  let c ← d.find? ctype
  c.fields.find? (fun x => x.name == f)

/-- Split a qualified `<ctype>.<field>` at the last dot. -/
def splitQual? (s : String) : Option (Ident × Ident) :=
  match (s.splitOn ".").reverse with
  | f :: o :: rest => some (".".intercalate (o :: rest).reverse, f)
  | _ => none

/-- The reftypes a record may describe. -/
def AttrTag.fits : AttrTag → Reftype → Bool
  -- `Thash` too: the fixed-bucket template of earlier rounds reads its bucket
  -- count from an `inlary` record. It goes when that template is retired.
  -- card `varlen`: a `Varlen` field's capacity (`Templates/Varlen.lean`)
  | .inlary, .Varlen => true
  | .inlary, r => r == .Inlary || r == .Thash
  | .smallstr, r => r == .Smallstr
  | .sortfld, r => r == .Atree || r == .Rbtree || r == .Bheap
  | .thash, r => r == .Thash
  | .llist, r => r == .Llist
  | .tary, r => r == .Tary
  -- card `ptrary-rest`: `amc` puts xrefs over a `Ptrary` (`isxref:N` there notwithstanding)
  | .xref, .Ptrary => true
  -- card `tier3-small`: and over a `Ptr` (a one-row index)
  | .xref, .Ptr => true
  | .xref, r => r.isxref
  | .ptrary, r => r == .Ptrary
  | .fbuf, r => r == .Fbuf
  -- card `cascdel`
  -- (card `tier3-small`: and a `Ptr` under an xref)
  -- (card `tier3-last`: and a `Bheap`)
  | .cascdel, r => r == .Llist || r == .Thash || r == .Ptrary || r == .Ptr || r == .Bheap
      || r == .Atree || r == .Rbtree   -- card `tier4`
  -- card `tier3-small`
  | .bitfld, r => r == .Bitfld
  -- card `tier4`
  | .charset, r => r == .Charset
  -- card `tier5-triage`: a bit set and a presence mask are one integer word
  | .fbitset, r => r == .Val
  | .pmaskfld, r => r == .Val
  -- card `t5c`: an array of pointers (a `Tary` of rows is a follow-up)
  | .fsort, r => r == .Ptrary
  -- card `t5b`
  | .fdec, r => r == .Val
  | .numstr, r => r == .Smallstr
  | .substr, r => r == .Val || r == .Pkey
  -- card `t6a`
  | .falias, r => r == .Alias
  -- card `t6b`: a string field
  | .fcmp, r => r == .Smallstr
  -- cards `lru`, `winmm`, `wheel`, `rangemap`
  | .lru, r => r == .Llist
  | .winmm, r => r == .Llist
  | .wheel, r => r == .Inlary
  | .rangemap, r => r == .Rbtree

/-- The width of an unsigned scalar, `0` for `bool` (card `tier3-small`). -/
def bitfldBits : CSubset.ScalarTy → Nat
  | .u8 => 8 | .u32 => 32 | .u64 => 64 | .bool => 0

/-- A scalar field of `ctype`, read by a sort, a hash or a condition. -/
def scalarField (d : Db) (ctype f : Ident) : Option CSubset.ScalarTy := do
  let fd ← d.field? ctype f
  if fd.reftype == .Val || fd.reftype == .Pkey then
    let c ← d.find? fd.arg
    c.scalar
  else none

/-- A `Smallstr` field of `ctype` used as a hash key, and its shape (card
`thash-strkey`). -/
def strKeyField? (d : Db) (ctype f : Ident) : Option (Nat × Strtype) := do
  let fd ← d.field? ctype f
  if fd.reftype == .Smallstr then
    let (n, st, _, _) ← d.smallstr? ctype f
    some (n, st)
  else none

/-- A `Thash` keyed by an `rpascal` `Smallstr`: the key field and its capacity. -/
def thashStrKey? (d : Db) (owner f : Ident) : Option (Ident × Nat) :=
  match d.attr? .thash owner f with
  | some (.thash c x _ _) =>
    match strKeyField? d c x with
    | some (n, .rpascal) => some (x, n)
    | _ => none
  | _ => none

/-! ### card `t5b`: `fdec`, `numstr`, `substr` -/

/-- The largest value of an `fdec`/`numstr` number type, and whether it is
signed: `u32`, `u64`, `i64` (the integer types AMCC has but `u8`). -/
def numLimit : Ident → Option (Nat × Bool)
  | "u32" => some (2 ^ 32 - 1, false)
  | "u64" => some (2 ^ 64 - 1, false)
  | "i64" => some (2 ^ 63 - 1, true)
  | _ => none

/-- An `fdec` record: an integer field (`u32`, `u64`, `i64`), `nplace` at
most 18 (`10^nplace + fraction` is printed as one `u64`) with `10^nplace`
within its type, not a bit set, not in a `cfmt` ctype. -/
def checkFdec (d : Db) (loc owner fname : Ident) (f : Field) (np : Nat) : List String :=
  (match numLimit f.arg with
   | none => [s!"{loc}: an fdec field must be u32, u64 or i64"]
   | some (L, _) =>
     if 1 ≤ np && np ≤ 18 && 10 ^ np ≤ L then [] else [s!"{loc}: nplace {np} must be 1..18 with 10^nplace at most {L}"])
  ++ (if (d.attr? .fbitset owner fname).isSome || (d.attr? .pmaskfld owner fname).isSome then
       [s!"{loc}: an fdec field cannot be a bit set"] else [])
  ++ (if d.cfmts.contains owner then
       [s!"{loc}: an fdec field in a cfmt ctype is not generated this round"] else [])

/-- A `numstr` record: an `rpascal` string, base 10, a `u32`, `u64` or `i64`
number, `min_len` at most 1. -/
def checkNumstr (d : Db) (loc owner fname : Ident) (nt : Ident) (b ml : Nat) : List String :=
  (match d.smallstr? owner fname with
   | some (_, .rpascal, _, _) => []
   | _ => [s!"{loc}: a numstr field must be an rpascal Smallstr"])
  ++ (if (numLimit nt).isSome then [] else [s!"{loc}: numtype {nt} is not generated (u32, u64, i64)"])
  ++ (if b == 10 then [] else [s!"{loc}: base {b} is not generated this round (base 10)"])
  ++ (if ml ≤ 1 then [] else [s!"{loc}: min_len {ml} (zero padding) is not generated this round"])

/-- `Pathcomp`'s steps: three characters each, a byte, then `L`/`R` twice. -/
def substrSteps (e : String) : Option (List (Nat × Bool × Bool)) :=
  let rec go : List Char → Option (List (Nat × Bool × Bool))
    | [] => some []
    | c :: a :: b :: rest =>
      if c.toNat < 256 && (a == 'L' || a == 'R') && (b == 'L' || b == 'R') then
        (go rest).map ((c.toNat, a == 'R', b == 'R') :: ·)
      else none
    | _ => none
  match go e.toList with
  | some [] => none
  | r => r

/-- A `substr` record: its field is not a stored field, its source an
`rpascal` string of the same ctype, its expression a list of steps, its
ctype not a `cfmt` one. -/
def checkSubstr (d : Db) (loc owner fname : Ident) (e c x : Ident) : List String :=
  (if (d.field? owner fname).isSome then [s!"{loc}: a substr field has no storage (its field line is dropped when read)"] else [])
  ++ (if c == owner then [] else [s!"{loc}: srcfield {c}.{x} is not a field of {owner}"])
  ++ (match d.smallstr? c x with
      | some (_, .rpascal, _, _) =>
        if ((d.field? c x).map (·.reftype)) == some .Smallstr then []
        else [s!"{loc}: srcfield {c}.{x} must be an rpascal Smallstr"]
      | _ => [s!"{loc}: srcfield {c}.{x} must be an rpascal Smallstr"])
  ++ (if (substrSteps e).isSome then [] else [s!"{loc}: expr {e} is not a list of <char><L|R><L|R> steps"])
  ++ (if d.cfmts.contains owner then [s!"{loc}: a substr field in a cfmt ctype is not generated this round"] else [])

/-- One record against the schema. -/
def checkRecord (d : Db) (a : Attr) : List String :=
  let loc := s!"{a.data.tag.name} {a.ctype}.{a.field}"
  -- card `t5b`: a substr field has no storage; the reader drops its field line
  if let .substr e c x := a.data then checkSubstr d loc a.ctype a.field e c x else
  match d.field? a.ctype a.field with
  | none => [s!"{loc}: no such field"]
  | some f =>
    (if a.data.tag.fits f.reftype then [] else [s!"{loc}: not a record for a {f.reftype.name} field"])
    ++ match a.data with
      | .inlary m n => if m ≤ n then [] else [s!"{loc}: min {m} exceeds max {n}"]
      | .smallstr .. => []
      | .sortfld c x =>
        (if c == f.arg then [] else [s!"{loc}: sort field {c}.{x} is not a field of {f.arg}"])
        ++ (match scalarField d c x with
            | some .bool | none => [s!"{loc}: sort field {c}.{x} is not an integer field"]
            | some _ => [])
      | .thash c x u o =>
        (if c == f.arg then [] else [s!"{loc}: hash field {c}.{x} is not a field of {f.arg}"])
        ++ (match scalarField d c x with
            | some .bool => [s!"{loc}: hash field {c}.{x} is not an integer field"]
            | some _ => []
            | none =>
              -- card `thash-strkey`: an `rpascal` `Smallstr` key, chained only
              match strKeyField? d c x with
              | some (_, .rpascal) => if o then [s!"{loc}: open:Y requires a scalar key"] else []
              | some _ => [s!"{loc}: key {c}.{x} is a padded Smallstr"]
              | none => [s!"{loc}: hash field {c}.{x} is not an integer field"])
        -- card `thash-nonunique`: `unique:N` for the chained hash
        ++ (if u || !o then [] else [s!"{loc}: open:Y requires unique:Y"])
      | .llist t n => if t && n then [] else [s!"{loc}: only havetail:Y havecount:Y is supported"]
      | .fbuf .. => []
      -- card `cascdel`
      | .cascdel =>
        (if f.reftype == .Thash && d.thashOpen a.ctype a.field then
          [s!"{loc}: cascdel on an open:Y Thash is not generated this round"] else [])
        ++ (if f.reftype == .Ptrary && !d.ptraryUnique a.ctype a.field then
          [s!"{loc}: Ptrary with unique:N cannot be cascdel"] else [])
        ++ (if (d.cascdelPool? f.arg).isSome then [] else [s!"{loc}: the element {f.arg} has no Tpool under the root"])
        ++ (if d.xrefReaches a.ctype a.field then [] else
          [s!"{loc}: {a.ctype}.{a.field} has no dmmeta.xref that Unxref reaches, so Delete would not take the row out"])
      | .tary al => if al then [s!"{loc}: aliased:Y (copying from an aryptr) is not generated this round"] else []
      -- card `ptrary`: `amc` requires heaplike:Y to be unique:Y (`amc.heaplike`)
      -- card `ptrary-rest`: heaplike:Y is generated
      | .ptrary u h =>
        if h && !u then [s!"{loc}: heaplike:Y requires unique:Y"] else []
      -- card `tier3-small`: the source is an integer `Val` of the same ctype,
      -- the run inside its width, the field itself a scalar
      -- card `tier4`: the expression by `checkAttrData`
      | .charset .. => []
      | .bitfld off w c x =>
        (if c == a.ctype then [] else [s!"{loc}: srcfield {c}.{x} is not a field of {a.ctype}"])
        ++ (match scalarField d c x with
            | some t =>
              if t == .bool then [s!"{loc}: srcfield {c}.{x} is not an integer field"]
              else if off + w ≤ bitfldBits t then []
              else [s!"{loc}: bits {off}..{off + w} do not fit in {c}.{x}"]
            | none => [s!"{loc}: srcfield {c}.{x} is not an integer field"])
        ++ (match (d.find? f.arg).bind Ctype.scalar with
            | some _ => []
            | none => [s!"{loc}: a Bitfld's arg must be a scalar"])
      -- card `tier5-triage`: one integer word; a mask has a bit per member
      -- card `t5b`
      | .fdec np _ => checkFdec d loc a.ctype a.field f np
      | .numstr nt b ml => checkNumstr d loc a.ctype a.field nt b ml
      | .substr .. => []
      | .fbitset | .pmaskfld _ =>
        (if a.data == .pmaskfld true then [s!"{loc}: filter_print:Y is not generated this round"] else [])
        ++ if f.reftype != .Val then [] else
        match scalarField d a.ctype a.field with
        | some .bool | none => [s!"{loc}: a bit set's word must be an integer field (u8, u32, u64)"]
        | some t =>
          let n := (d.pmaskMembers a.ctype).length
          if a.data.tag == .pmaskfld && bitfldBits t < n then
            [s!"{loc}: out of bits: {n} members in a {bitfldBits t}-bit mask"]
          else []
      | .xref ic via =>
        -- card `thash-g-ixspec`: an xref over a string-keyed hash is accepted
        (match Cond.parse ic with
         | .error e => [s!"{loc}: inscond: {e}"]
         | .ok c => c.fields.filterMap (fun (x, isB) =>
             match scalarField d f.arg x with
             | none => some s!"{loc}: inscond reads {x}, not a scalar field of {f.arg}"
             | some t => if (t == .bool) == isB then none
                         else some s!"{loc}: inscond uses {x} as {if isB then "a bool" else "a number"}"))
        ++ (if via.isEmpty then []
            else match splitQual? via with
              | none => [s!"{loc}: via {via} is not <ctype>.<field>"]
              | some (vc, vf) =>
                match d.field? vc vf with
                | none => [s!"{loc}: via {via}: no such field"]
                | some u =>
                  (if vc == f.arg then [] else [s!"{loc}: via {via} is not a field of {f.arg}"])
                  ++ (if u.reftype == .Upptr && u.arg == a.ctype then []
                      else [s!"{loc}: via {via} is not an Upptr to {a.ctype}"]))
        -- card `ptrary-rest`: a `unique:N` array keeps no flag on the row for `Unxref` to test
        ++ (if f.reftype == .Ptrary && !d.ptraryUnique a.ctype a.field then
              [s!"{loc}: an xref over a unique:N Ptrary is not generated (the row has no membership flag)"]
            else [])
      -- card `t5c`: a field of the element, read as a number; not a heap-like array
      | .fsort _ c x =>
        (if c == f.arg then [] else [s!"{loc}: sort field {c}.{x} is not a field of {f.arg}"])
        ++ (match d.field? c x with
            | some g => if g.arg == "i64" then [s!"{loc}: sort field {c}.{x} is an i64 (sorted unsigned)"] else []
            | none => [])
        ++ (match scalarField d c x with
            | some _ => []
            | none => [s!"{loc}: sort field {c}.{x} is not a scalar field"])
        ++ (if d.ptraryHeap a.ctype a.field then [s!"{loc}: a heap-like Ptrary is not sorted"] else [])
      -- card `t6a`: the source a scalar `Val` of the same ctype and the same type
      | .falias c x =>
        (if c == a.ctype then [] else [s!"{loc}: srcfield {c}.{x} is not a field of {a.ctype}"])
        ++ (match d.field? c x with
            | some g =>
              if g.reftype == .Val && g.arg == f.arg && g.arg != "i64" && ((d.find? g.arg).bind Ctype.scalar).isSome then []
              else [s!"{loc}: srcfield {c}.{x} is not a u8, u32, u64 or bool Val of the alias's type {f.arg}"]
            | none => [s!"{loc}: srcfield {c}.{x}: no such field"])
      -- card `t6b`: an `rpascal` string
      | .fcmp .. =>
        match d.smallstr? a.ctype a.field with
        | some (_, .rpascal, _, _) => []
        | _ => [s!"{loc}: only an rpascal Smallstr is compared this round"]
      -- card `lru`: doubly-linked list with tail & count; `agefld` u64 on elem; `max` u32 on owner;
      -- `MakeRoom`/`Expire` need a root `Tpool` and a reachable `dmmeta.xref` on the list
      | .lru ageOpt maxOpt =>
        (match d.attr? .llist a.ctype a.field with
         | some (.llist false _) | some (.llist _ false) =>
           [s!"{loc}: needs a doubly linked list with a tail"]
         | _ => [])
        ++ (match ageOpt with
            | none => []
            | some (ac, af) =>
              (if ac == f.arg then [] else [s!"{loc}: agefld {ac}.{af} is not a field of {f.arg}"])
              ++ (match d.field? ac af with
                  | some g =>
                    if (g.reftype == .Val || g.reftype == .Pkey) && g.arg == "u64" then []
                    else [s!"{loc}: agefld {ac}.{af} must be a u64 Val or Pkey field"]
                  | none => [s!"{loc}: agefld {ac}.{af}: no such field"]))
        ++ (match maxOpt with
            | none => []
            | some (mc, mf) =>
              (if mc == a.ctype then [] else [s!"{loc}: max {mc}.{mf} is not a field of {a.ctype}"])
              ++ (match d.field? mc mf with
                  | some g =>
                    if (g.reftype == .Val || g.reftype == .Pkey) && g.arg == "u32" then []
                    else [s!"{loc}: max {mc}.{mf} must be a u32 Val or Pkey field"]
                  | none => [s!"{loc}: max {mc}.{mf}: no such field"]))
        ++ (if ageOpt.isSome || maxOpt.isSome then
              (if (d.cascdelPool? f.arg).isSome then []
               else [s!"{loc}: the element {f.arg} has no Tpool under the root"])
              ++ (if d.xrefReaches a.ctype a.field then []
                  else [s!"{loc}: {a.ctype}.{a.field} has no dmmeta.xref that Unxref reaches, so Delete would not take the row out"])
            else [])
      -- card `winmm`: two distinct `Llist`s of one owner over one element, unsigned integer `valfld`,
      -- and no `dmmeta.xref` removing from the middle of either list
      | .winmm (mc, mf) (vc, vf) _ =>
        (if mc == a.ctype then [] else [s!"{loc}: monofld {mc}.{mf} is not a field of {a.ctype}"])
        ++ (if mf != a.field then [] else [s!"{loc}: monofld {mc}.{mf} must be distinct from {a.ctype}.{a.field}"])
        ++ (match d.field? mc mf with
            | some g =>
              (if g.reftype == .Llist then [] else [s!"{loc}: monofld {mc}.{mf} is not an Llist field"])
              ++ (if g.arg == f.arg then [] else [s!"{loc}: monofld {mc}.{mf} does not index {f.arg}"])
            | none => [s!"{loc}: monofld {mc}.{mf}: no such field"])
        ++ (if vc == f.arg then [] else [s!"{loc}: valfld {vc}.{vf} is not a field of {f.arg}"])
        ++ (match d.field? vc vf with
            | some g =>
              if (g.reftype == .Val || g.reftype == .Pkey) && (g.arg == "u8" || g.arg == "u32" || g.arg == "u64") then []
              else [s!"{loc}: valfld {vc}.{vf} must be a u8, u32 or u64 Val or Pkey field"]
            | none => [s!"{loc}: valfld {vc}.{vf}: no such field"])
        ++ (if d.xrefReaches a.ctype a.field || d.xrefReaches mc mf then
              [s!"{loc}: winmm lists cannot have a reachable dmmeta.xref (middle removal breaks the monotonic invariant)"]
            else [])
      -- card `wheel` (Stage A): fixed-size `Inlary` (`min = max > 0`) of slot structs, each owning
      -- an `Llist` of timers (`listfld`), `u64` `duefld` on timer, `u64` `nowfld` and `u32` `cntfld` on owner
      | .wheel (lc, lf) (dc, df) (nc, nf) (cc, cf) =>
        (match d.attr? .inlary a.ctype a.field with
         | some (.inlary mn mx) =>
           if mn == mx && 0 < mx && mx < CSubset.Wf.u32Bound then []
           else [s!"{loc}: {a.ctype}.{a.field} must be a fixed-size Inlary (min = max > 0)"]
         | _ => [s!"{loc}: {a.ctype}.{a.field} needs a dmmeta.inlary record"])
        ++ (if lc == f.arg then [] else [s!"{loc}: listfld {lc}.{lf} is not a field of slot ctype {f.arg}"])
        ++ (match d.field? lc lf with
            | some g =>
              (if g.reftype == .Llist then [] else [s!"{loc}: listfld {lc}.{lf} is not an Llist field"])
              ++ (if dc == g.arg then [] else [s!"{loc}: duefld {dc}.{df} is not a field of timer ctype {g.arg}"])
              ++ (match d.field? dc df with
                  | some dfd =>
                    if (dfd.reftype == .Val || dfd.reftype == .Pkey) && dfd.arg == "u64" then []
                    else [s!"{loc}: duefld {dc}.{df} must be a u64 Val or Pkey field"]
                  | none => [s!"{loc}: duefld {dc}.{df}: no such field"])
            | none => [s!"{loc}: listfld {lc}.{lf}: no such field"])
        ++ (if nc == a.ctype then [] else [s!"{loc}: nowfld {nc}.{nf} is not a field of {a.ctype}"])
        ++ (match d.field? nc nf with
            | some nfd =>
              if (nfd.reftype == .Val || nfd.reftype == .Pkey) && nfd.arg == "u64" then []
              else [s!"{loc}: nowfld {nc}.{nf} must be a u64 Val or Pkey field"]
            | none => [s!"{loc}: nowfld {nc}.{nf}: no such field"])
        ++ (if cc == a.ctype then [] else [s!"{loc}: cntfld {cc}.{cf} is not a field of {a.ctype}"])
        ++ (match d.field? cc cf with
            | some cfd =>
              if (cfd.reftype == .Val || cfd.reftype == .Pkey) && cfd.arg == "u32" then []
              else [s!"{loc}: cntfld {cc}.{cf} must be a u32 Val or Pkey field"]
            | none => [s!"{loc}: cntfld {cc}.{cf}: no such field"])
        ++ (if nf != cf && nf != a.field && cf != a.field then []
            else [s!"{loc}: nowfld, cntfld and slot field must be distinct fields of {a.ctype}"])
      -- card `rangemap`: disjoint `[lo, hi)` intervals over an `Rbtree` sorted by `lofld`
      | .rangemap (lc, lf) (hc, hf) =>
        (match d.attr? .sortfld a.ctype a.field with
         | some (.sortfld sc sf) =>
           if sc == lc && sf == lf then []
           else [s!"{loc}: the sort field must be lofld ({lc}.{lf})"]
         | _ => [s!"{loc}: the sort field must be lofld ({lc}.{lf})"])
        ++ (if lc == f.arg then [] else [s!"{loc}: lofld {lc}.{lf} is not a field of {f.arg}"])
        ++ (if hc == f.arg then [] else [s!"{loc}: hifld {hc}.{hf} is not a field of {f.arg}"])
        ++ (if lf != hf then [] else [s!"{loc}: lofld and hifld must be distinct fields of {f.arg}"])
        ++ (match d.field? lc lf, d.field? hc hf with
            | some lfd, some hfd =>
              let okT (g : Field) := (g.reftype == .Val || g.reftype == .Pkey) && (g.arg == "u8" || g.arg == "u32" || g.arg == "u64")
              (if okT lfd then [] else [s!"{loc}: lofld {lc}.{lf} must be a u8, u32 or u64 Val or Pkey field"])
              ++ (if okT hfd then [] else [s!"{loc}: hifld {hc}.{hf} must be a u8, u32 or u64 Val or Pkey field"])
              ++ (if lfd.arg == hfd.arg then [] else [s!"{loc}: lofld {lc}.{lf} ({lfd.arg}) and hifld {hc}.{hf} ({hfd.arg}) must have the same type"])
            | none, _ => [s!"{loc}: lofld {lc}.{lf}: no such field"]
            | _, none => [s!"{loc}: hifld {hc}.{hf}: no such field"])

/-- Every record against the schema, and no field described twice by one
table. -/
def checkRecords (d : Db) : List String :=
  d.attrs.flatMap (checkRecord d)
  ++ (dups (d.attrs.map (fun a => a.data.tag.name ++ " " ++ a.ctype ++ "." ++ a.field))).map
       (fun n => s!"{n}: declared twice")

/-! ## Layout order

`amc` emits structs in dependency order whatever order the ctypes are declared
in; AMCC's checker asks a layout-carrying field to name a ctype declared
earlier. `layoutSorted` reorders the ctypes so that holds whenever the layout
graph is acyclic (stable: independent ctypes keep their order), and `--ssim`
checks and generates from the sorted schema. -/

/-- The ctypes a ctype embeds. -/
def Ctype.layoutDeps (c : Ctype) : List Ident :=
  -- A `Tary` holds a pointer to an array of its elements, and C wants the
  -- element type complete there, so it orders like an embedding.
  -- (card `lary`: so does a `Lary`'s level pointer.)
  -- (card `t6c`: and so does an `Opt`, whose record AMCC stores inline.)
  c.fields.filterMap (fun f => if f.reftype.layoutDep || f.reftype == .Tary || f.reftype == .Lary
    || f.reftype == .Opt then some f.arg else none)

/-- One round of the stable sort: the first ctype all of whose embedded ctypes
are placed (or are not declared here). -/
def layoutSortAux (names : List Ident) : Nat → List Ctype → List Ctype → List Ctype
  | 0, done, rest => done ++ rest
  | k + 1, done, rest =>
    match rest.find? (fun c => c.layoutDeps.all (fun x =>
        !names.contains x || done.any (fun p => p.name == x))) with
    | none => done ++ rest
    | some c => layoutSortAux names k (done ++ [c]) (rest.filter (fun x => x.name != c.name))

/-- The schema with its ctypes in layout order. -/
def Db.layoutSorted (d : Db) : Db :=
  { d with ctypes := layoutSortAux (d.ctypes.map Ctype.name) d.ctypes.length [] d.ctypes }

/-- The C name a field contributes to every generated symbol built from it:
`<ctype>_<field>`. Every template prefixes its operation names with this, so
two fields sharing it collide in the emitted translation unit however few
templates run. -/
def qualName (c : Ident) (f : Ident) : Ident := mangle c ++ "_" ++ mangle f

/-- Every field's C name, across the schema — what a generated field name
could collide with. -/
def fieldCNames (d : Db) : List Ident :=
  d.ctypes.flatMap (fun c => c.fields.map (fun f => mangle f.name))

/-- Every `<ctype>_<field>` in the schema. -/
def qualNames (d : Db) : List Ident :=
  d.ctypes.flatMap (fun c => c.fields.map (fun f => qualName c.name f.name))

/-! ### card `t5a`: `dmmeta.fconst` -/

/-- The constants of field `owner.f`, in file order. -/
def fconstsOf (d : Db) (owner f : Ident) : List Fconst :=
  d.fconsts.filter (fun k => k.ctype == owner && k.field == f)

/-- Every `fconst` against the schema: an integer `Val`/`Pkey` field that is
not a bit set or a `Bitfld`'s source, of a ctype without a `cfmt`; a value
within the field's width; a name that is a C identifier's tail, once per
field. -/
def checkFconsts (d : Db) : List String :=
  d.fconsts.flatMap (fun k =>
    let loc := s!"fconst {k.ctype}.{k.field}/{k.name}"
    match d.field? k.ctype k.field with
    | none => [s!"{loc}: no such field"]
    | some f =>
      (if f.reftype == .Val || f.reftype == .Pkey then [] else
        [s!"{loc}: constants of a {f.reftype.name} field are not generated"])
      ++ (match scalarField d k.ctype k.field with
          | some .bool | none =>
            [s!"{loc}: only an integer field (u8, u32, u64) gets constants this round (amc's string constants are const char *)"]
          | some t => if k.value < 2 ^ bitfldBits t then [] else [s!"{loc}: value {k.value} does not fit in the field"])
      ++ (if k.name.isEmpty then [s!"{loc}: an empty name"] else [])
      ++ (if k.name.all (fun c => c.isAlphanum || c == '_') then [] else
        [s!"{loc}: the name is not made of letters, digits and _"])
      ++ (if d.bitsetQ k.ctype k.field || d.attrs.any (fun a => match a.data with
            | .bitfld _ _ c x => c == k.ctype && x == k.field
            | _ => false) then
          [s!"{loc}: a bit set or a Bitfld's source gets no constant functions (amc: FieldBitsetQ)"] else [])
      ++ (if d.cfmts.contains k.ctype then
          [s!"{loc}: {k.ctype} has a cfmt; reading and printing a named field in the ssim line is not generated this round"]
          else []))
  ++ (dups (d.fconsts.map (fun k => s!"{k.ctype}.{k.field}/{k.name}"))).map (fun n => s!"fconst {n}: declared twice")

/-- Violations, empty when the schema is well-formed. Checked against the db
**with builtins**, so `u32` and friends resolve. -/
def check (d : Db) : List String :=
  let full := d.withBuiltins
  (dups full.names).map (fun n => s!"duplicate ctype: {n}")
    -- `c ++ "_" ++ f` is **not** injective in the pair: ctype `a` with field
    -- `b_c` and ctype `a_b` with field `c` both qualify to `a_b_c`, and every
    -- generated symbol is built by suffixing that. Without this clause a legal
    -- schema can emit two functions with one name — and the accessor laws in
    -- `Templates/Upptr.lean` and friends, which assume the name resolves to
    -- the definition, would be vacuous for it with nothing to notice.
    -- Mangling is not injective — `a.b` and `a_b` both become `a_b` — so the
    -- collision it reintroduces is caught here rather than dodged inside the
    -- mapping. `docs/CONFORMANCE.md` §the headline is why the mapping exists.
    ++ (dups (full.ctypes.map (fun c => mangle c.name))).map
         (fun n => s!"two ctypes generate the same C name: {n}")
    ++ (dups (qualNames full)).map
         (fun n => s!"two fields generate the same C name: {n}")
    ++ (match d.root with
        | none   => []
        | some r =>
          match full.find? r with
          | none   => [s!"root ctype {r} is not declared"]
          | some c => if c.scalar.isSome then [s!"root ctype {r} is a scalar"] else [])
    ++ full.ctypes.zipIdx.flatMap (fun ci =>
        checkCtype full ((full.ctypes.take ci.2).map Ctype.name) ci.1)
    -- A declared field whose name is one a template would *generate* on the
    -- same struct: `task_row.zdl_todo_next` against `TaskDb.zdl_todo`. The
    -- struct then has two fields of one name, which `Dmmeta.check` accepted
    -- and `CSubset.Wf.check` rejected until this clause existed.
    ++ full.ctypes.flatMap (fun c => c.fields.filterMap (fun f =>
         if clashesGenerated (fieldCNames full) (mangle f.name) then
           some s!"{c.name}.{f.name}: collides with a field a template generates"
         else none))
    ++ checkRecords full

def wf (d : Db) : Bool := (check d).isEmpty

/-! ## Examples

Small, and chosen to exercise what the old model could not express. -/

namespace Examples

/-- A record with a key and two values — the shape the array-table template
consumes today, now written as a ctype whose fields name other ctypes. -/
def orderRow : Ctype where
  name   := "order_row"
  fields :=
    [ { name := "id",    arg := "u64", reftype := .Pkey }
    , { name := "price", arg := "u64", reftype := .Val }
    , { name := "qty",   arg := "u64", reftype := .Val } ]

/-- A parent record. -/
def levelRow : Ctype where
  name   := "level_row"
  fields := [{ name := "price", arg := "u64", reftype := .Pkey }]

/-- A child that **points at another ctype** — inexpressible before this file.
`p_level` is an up-pointer; `zd_child` is an intrusive list *of the same
ctype*, which is legal precisely because a list does not carry layout. -/
def childRow : Ctype where
  name   := "child_row"
  fields :=
    [ { name := "id",      arg := "u64",       reftype := .Pkey }
    , { name := "p_level", arg := "level_row", reftype := .Upptr }
    , { name := "zd_next", arg := "child_row", reftype := .Llist } ]

/-- The database ctype: its fields are the pools and the indexes, exactly as
`amc`'s `FDb` is a ctype whose fields are `Lary`s and `Thash`es. -/
def db : Ctype where
  name   := "Db"
  fields :=
    [ { name := "level",     arg := "level_row", reftype := .Lary }
    , { name := "child",     arg := "child_row", reftype := .Lary }
    , { name := "ind_child", arg := "child_row", reftype := .Thash } ]

def relational : Db :=
  { ctypes := [levelRow, childRow, db], root := some "Db"
  , attrs := [{ ctype := "Db", field := "ind_child", data := .thash "child_row" "id" true }] }

/-- checked by: `lake build` -/
example : check { ctypes := [orderRow] } = [] := rfl

/-- **Two fields that print to the same C name are rejected.** `a`/`b_c` and
`a_b`/`c` both qualify to `a_b_c`, and every generated symbol is that name with
a suffix — so without this the emitted translation unit would declare two
functions called `a_b_c_Get`, and the accessor laws, which assume the name
resolves to *the* definition, would be vacuous for a legal schema.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "a",   fields := [{ name := "b_c", arg := "u32",
                                        reftype := .Val }] }
        , { name := "a_b", fields := [{ name := "c",   arg := "u32",
                                        reftype := .Val }] } ] }
    = ["two fields generate the same C name: a_b_c"] := rfl

/-- The same two ctypes with names that do not collide are accepted, so the
clause rejects the collision and not the shape.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "a",   fields := [{ name := "bc",  arg := "u32",
                                        reftype := .Val }] }
        , { name := "a_b", fields := [{ name := "c",   arg := "u32",
                                        reftype := .Val }] } ] }
    = [] := rfl

/-- **An up-pointer needs something to point at.** This clause was missing,
and its absence was the second hole the every-schema proofs found: the schema
below passed `Dmmeta.check` and the generated accessors failed
`CSubset.Wf.check` with four type errors, because `row->f = NULL` has type
`u64 *` in the struct and `parent *` in the emitted assignment.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "child_row"
          , fields := [{ name := "p_x", arg := "u64", reftype := .Upptr }] } ] }
    = ["child_row.p_x: Upptr needs a record, and u64 is a machine scalar"] := rfl

/-- The same for an index: threading machine scalars on a list is not a
thing the templates can emit. -/
example : check
    { ctypes :=
        [ { name := "D"
          , fields := [{ name := "zdl", arg := "u32", reftype := .Llist }] } ] }
    = ["D.zdl: Llist needs a record, and u32 is a machine scalar"] := rfl

/-- `Pkey` is deliberately exempt: a key *is* a scalar in the common case, and
`fieldTy` lowers it to the scalar rather than to a pointer. -/
example : check
    { ctypes :=
        [ { name := "r", fields := [{ name := "id", arg := "u64",
                                      reftype := .Pkey }] } ] } = [] := rfl

/-! ### Names a template would generate -/

/-- **A field named what a template generates is rejected.** `TaskDb.zdl_todo`
is an `Llist`, so the element struct gains `zdl_todo_next`; a schema declaring
that field too produced a struct with two fields of one name, which
`Dmmeta.check` accepted and `CSubset.Wf.check` rejected.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "task_row"
          , fields := [ { name := "id", arg := "u64", reftype := .Pkey }
                      , { name := "zdl_todo_next", arg := "u64",
                          reftype := .Val } ] }
        , { name := "TaskDb"
          , fields := [{ name := "zdl_todo", arg := "task_row",
                         reftype := .Llist }] } ]
      , root := some "TaskDb" }
    = ["task_row.zdl_todo_next: collides with a field a template generates"] := rfl

/-- **A field merely *ending* in a generated suffix is fine.** The blanket rule
was tried first and rejected this file's own `child_row.zd_next`, and would
reject `c_next`, `line_n` and `prev_head` in the real corpus. The collision
needs the stripped prefix to be a declared field name.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "r"
          , fields := [{ name := "zd_next", arg := "u64", reftype := .Val }] } ] }
    = [] := rfl

/-! ### Mangling, against `amc::strptr_PrintCppIdent` -/

/-- A plain name is its own C identifier. -/
example : mangle "task_row" = "task_row" := rfl
/-- A namespace-qualified name is the whole point. -/
example : mangle "abt.FArch" = "abt_FArch" := rfl
example : mangle "dmmeta.Ctype" = "dmmeta_Ctype" := rfl
/-- The three examples in `amc`'s own comment. -/
example : mangle "ab.cd" = "ab_cd" := rfl
example : mangle "+-$" = "P__" := rfl
example : mangle "int" = "int_" := rfl
/-- ...and the two degenerate ones. `amc` masks C++ keywords; we mask C's,
because that is what we emit. -/
example : mangle "" = "_" := rfl
example : mangle "3x" = "_3x" := rfl
/-- A character no substitution rescues passes through, and the checker then
rejects it by name rather than the mapping silently swallowing it. -/
example : mangle "a~b" = "a~b" := rfl

/-! ### The collision mangling reintroduces, and where it is caught -/

/-- **`a.b` and `a_b` mangle to the same C name.** The mapping does not dodge
this; the checker rejects it, which is the same discipline the field-level
qualified-name clause has used since 47ecf60.

checked by: `lake build` -/
example : check
    { ctypes := [ { name := "a.b", fields := [{ name := "x", arg := "u32",
                                                reftype := .Val }] }
                , { name := "a_b", fields := [{ name := "y", arg := "u32",
                                                reftype := .Val }] } ] }
    = ["two ctypes generate the same C name: a_b"] := rfl

/-- And the field-level form, now reachable through the dot: `a.b_c` and
`a_b.c` both qualify to `a_b_c`. -/
example : check
    { ctypes := [ { name := "a",   fields := [{ name := "b.c", arg := "u32",
                                                reftype := .Val }] }
                , { name := "a.b", fields := [{ name := "c",   arg := "u32",
                                                reftype := .Val }] } ] }
    = ["two fields generate the same C name: a_b_c"] := rfl

/-- A qualified schema is otherwise accepted, which is the whole point of the
change: this one was rejected outright before.

checked by: `lake build` -/
example : check
    { ctypes :=
        [ { name := "dev.Arch", fields := [{ name := "arch", arg := "u64",
                                             reftype := .Pkey }] }
        , { name := "abt.FArch"
          , fields := [{ name := "p_arch", arg := "dev.Arch",
                         reftype := .Upptr }] } ] } = [] := rfl

/-- ...and it lowers to C identifiers. -/
example : (genStructs
    { ctypes :=
        [ { name := "dev.Arch", fields := [{ name := "arch", arg := "u64",
                                             reftype := .Pkey }] }
        , { name := "abt.FArch"
          , fields := [{ name := "p_arch", arg := "dev.Arch",
                         reftype := .Upptr }] } ] }).map
    (fun sd => (sd.name, sd.fields.map Prod.fst))
    = [("dev_Arch", ["arch"]), ("abt_FArch", ["p_arch"])] := rfl

-- A ctype referring to other ctypes, one of them itself, is accepted. `#guard`
-- rather than `rfl`: `check` now mangles every name and tests every field
-- against the reserved suffixes, and kernel-normalising that for the largest
-- example is past the boundary `CLAUDE.md` draws.
-- checked by: `lake build`
#guard check relational == []

/-- The row lowers to the struct the C subset expects. `Pkey` at scalar
argument stays a scalar; `Upptr` becomes a pointer; the `Llist` link has no
inline representation of its own yet, so it contributes no field.

checked by: `lake build` -/
example : structOf relational.withBuiltins Examples.childRow =
    { name   := "child_row"
    , fields := [("id", .scalar .u64), ("p_level", .ptr (.strct "level_row"))] } := rfl

/-- An unknown `arg` is caught. -/
example : check { ctypes := [{ name := "a", fields := [{ name := "f", arg := "nope", reftype := .Val }] }] }
    = ["a.f: unknown ctype nope"] := rfl

/-- A `Val` field embeds its argument, so a forward reference is rejected —
this is what keeps struct nesting acyclic. -/
example : check { ctypes :=
    [ { name := "a", fields := [{ name := "b", arg := "b", reftype := .Val }] }
    , { name := "b", fields := [{ name := "x", arg := "u32", reftype := .Val }] } ] }
    = ["a.b: b is not declared earlier, and Val needs its layout"] := rfl

/-- The *same* forward reference through an up-pointer is fine: a pointer
needs the name, not the layout. -/
example : check { ctypes :=
    [ { name := "a", fields := [{ name := "p_b", arg := "b", reftype := .Upptr }] }
    , { name := "b", fields := [{ name := "x", arg := "u32", reftype := .Val }] } ] }
    = [] := rfl

/-- A field may not shadow the generated-local namespace. -/
example : check { ctypes := [{ name := "a", fields := [{ name := "_i", arg := "u32", reftype := .Val }] }] }
    = ["a._i: leading underscore is reserved for generated locals"] := rfl

/-- Two `Base` fields is not single inheritance. -/
example : check { ctypes :=
    [ { name := "b", fields := [{ name := "x", arg := "u32", reftype := .Val }] }
    , { name := "c", fields := [{ name := "y", arg := "u32", reftype := .Val }] }
    , { name := "a", fields := [{ name := "b", arg := "b", reftype := .Base },
                                { name := "c", arg := "c", reftype := .Base }] } ] }
    = ["a: more than one Base field"] := rfl

/-- The fixed-capacity table, expressed in this model: a database ctype whose
`row` field is an `Inlary` bounded at 4.

Note where the capacity is. It belongs to the **storage field**, not to
`order_row` — the row type says nothing about how many of them exist, which is
what lets the same ctype be held in a bounded array here and in a growable
pool elsewhere. -/
def boundedDb : Db where
  ctypes :=
    [ orderRow
    , { name   := "OrderDb"
      , fields := [{ name := "row", arg := "order_row", reftype := .Inlary }] } ]
  attrs  := [{ ctype := "OrderDb", field := "row", data := .inlary 0 4 }]
  root   := some "OrderDb"

/-- The dynamic chunk pool table: a database ctype with a Tpool field. -/
def tpoolDb : Db where
  ctypes :=
    [ orderRow
    , { name   := "OrderDb"
      , fields := [{ name := "row", arg := "order_row", reftype := .Tpool }] } ]
  root   := some "OrderDb"

/-- checked by: `lake build` -/
example : check boundedDb = [] := rfl
example : check tpoolDb = [] := rfl

/-- An `Inlary` without a declared bound is rejected: there is no capacity to
emit. -/
example : check { boundedDb with attrs := [] }
    = ["OrderDb.row: Inlary needs a dmmeta.inlary record"] := rfl

/-- And a bound that is not a legal C array size is rejected too.

This clause was **missing**, and its absence was a real hole rather than a
cosmetic one: `max:0` passed `Dmmeta.check` and `Layout.layoutCheck`, and the
generated program was then *rejected* by `CSubset.Wf.check` with
`"D.row: bad array size"`. The front end accepted what the back end could not
emit, which is the failure `docs/GOALS.md`'s standing rule is about, and it is
why `Layout.LayoutWellFormed` could not be proved as stated.

checked by: `lake build` -/
example : check { boundedDb with
      attrs := [{ ctype := "OrderDb", field := "row", data := .inlary 0 0 }] }
    = ["OrderDb.row: Inlary bound 0 is not a legal array size"] := rfl

/-- The other end of the range, where the bound would not survive the `u32`
literal the generator emits. -/
example : check { boundedDb with
      attrs := [{ ctype := "OrderDb", field := "row"
                , data := .inlary 0 4294967296 }] }
    = ["OrderDb.row: Inlary bound 4294967296 is not a legal array size"] := rfl

/-- A root that names nothing is rejected. -/
example : check { boundedDb with root := some "Nope" }
    = ["root ctype Nope is not declared"] := rfl

/-! ### The reftype table, spot-checked against `dmmeta/reftype.ssim` -/

/-- checked by: `lake build` -/
example : Reftype.stableAddresses .Lary = true := rfl
/-- The distinction `Amcc.Spec.Pool.moving_not_stable` proves is real. -/
example : Reftype.stableAddresses .Tary = false := rfl
/-- checked by: `lake build` -/
example : Reftype.isxref .Thash = true := rfl
example : Reftype.isxref .Ptrary = false := rfl
example : Reftype.usebasepool .Lary = true := rfl
example : Reftype.up .Upptr = true := rfl
example : Reftype.layoutDep .Val = true := rfl
example : Reftype.layoutDep .Llist = false := rfl

/-- `dmmeta/reftype.ssim` has thirty-six rows plus AMCC's `Ufind`, so `Reftype.all` has
thirty-seven entries. A constructor added without a line in `all` fails here.

checked by: `lake build` -/
example : Reftype.all.length = 37 := rfl

/-- `name` is injective on the vocabulary, so `ofName?` inverts it — which is
what the ssim front end needs and what makes a mistyped name a diagnostic
rather than a wrong reftype.

checked by: `lake build` -/
example : (Reftype.all.map Reftype.name).eraseDups.length = 37 := rfl

/-- checked by: `lake build` -/
example : Reftype.all.all (fun r => Reftype.ofName? r.name == some r) = true := rfl

/-! ### The records of round 1: `sortfld`, `thash`, `llist`, `xref`, `inlary min`

One rejection per rule, each with its exact error list, against a small
schema that is accepted as it stands. -/

def r1Base : Db :=
  { ctypes :=
      [ { name := "It", fields := [ { name := "id", arg := "u64", reftype := .Pkey }
                                  , { name := "on", arg := "bool", reftype := .Val }
                                  , { name := "p_d", arg := "D", reftype := .Upptr } ] }
      , { name := "D", fields := [ { name := "ind_it", arg := "It", reftype := .Thash }
                                 , { name := "tr_it", arg := "It", reftype := .Atree }
                                 , { name := "zd_it", arg := "It", reftype := .Llist } ] } ]
  , attrs :=
      [ { ctype := "D", field := "ind_it", data := .thash "It" "id" true }
      , { ctype := "D", field := "tr_it", data := .sortfld "It" "id" }
      , { ctype := "D", field := "zd_it", data := .llist true true }
      , { ctype := "D", field := "zd_it", data := .xref "row.on && row.id != 0" "It.p_d" } ]
  , root := some "D" }

def r1With (a : Attr) : Db := { r1Base with attrs := r1Base.attrs.map (fun b =>
  if b.ctype == a.ctype && b.field == a.field && b.data.tag == a.data.tag then a else b) }

-- checked by: `lake build`
#guard check r1Base == []
-- an Atree without its sort field
#guard check { r1Base with attrs := r1Base.attrs.filter (fun a => a.data.tag != .sortfld) }
  == ["D.tr_it: Atree needs a dmmeta.sortfld record"]
-- a sort field on another ctype
#guard check (r1With { ctype := "D", field := "tr_it", data := .sortfld "D" "zd_it" })
  == ["sortfld D.tr_it: sort field D.zd_it is not a field of It",
      "sortfld D.tr_it: sort field D.zd_it is not an integer field"]
-- a hash over a bool
#guard check (r1With { ctype := "D", field := "ind_it", data := .thash "It" "on" true })
  == ["thash D.ind_it: hash field It.on is not an integer field"]
-- a non-unique hash (card `thash-nonunique`)
#guard check (r1With { ctype := "D", field := "ind_it", data := .thash "It" "id" false }) == []
-- a non-unique open hash
#guard check (r1With { ctype := "D", field := "ind_it", data := .thash "It" "id" false true })
  == ["thash D.ind_it: open:Y requires unique:Y"]
-- a list without its tail
#guard check (r1With { ctype := "D", field := "zd_it", data := .llist false true })
  == ["llist D.zd_it: only havetail:Y havecount:Y is supported"]
-- an inscond the language does not have
#guard check (r1With { ctype := "D", field := "zd_it", data := .xref "row.id < 3" "It.p_d" })
  == ["xref D.zd_it: inscond: unexpected character <"]
-- an inscond reading a number as a bool
#guard check (r1With { ctype := "D", field := "zd_it", data := .xref "row.id" "It.p_d" })
  == ["xref D.zd_it: inscond uses id as a bool"]
-- a via that is not an up-pointer to the owner
#guard check (r1With { ctype := "D", field := "zd_it", data := .xref "true" "It.id" })
  == ["xref D.zd_it: via It.id is not an Upptr to D"]
-- a record on a field of another reftype
#guard check { r1Base with attrs := r1Base.attrs ++ [{ ctype := "D", field := "zd_it", data := .sortfld "It" "id" }] }
  == ["sortfld D.zd_it: not a record for a Llist field"]
-- a tary record: aliased:N is read, aliased:Y is not generated
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "t", arg := "E", reftype := .Tary }] } ]
             , attrs := [{ ctype := "R", field := "t", data := .tary false }] } == []
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "t", arg := "E", reftype := .Tary }] } ]
             , attrs := [{ ctype := "R", field := "t", data := .tary true }] }
  == ["tary R.t: aliased:Y (copying from an aryptr) is not generated this round"]
-- card `ptrary`: a ptrary record is required; unique:Y and unique:N are read,
-- heaplike:Y needs unique:Y (card `ptrary-rest`: and is generated)
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ] }
  == ["R.p: Ptrary needs a dmmeta.ptrary record"]
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ]
             , attrs := [{ ctype := "R", field := "p", data := .ptrary false false }] } == []
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ]
             , attrs := [{ ctype := "R", field := "p", data := .ptrary true true }] } == []
#guard check { ctypes := [ { name := "E", fields := [{ name := "a", arg := "u64", reftype := .Val }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ]
             , attrs := [{ ctype := "R", field := "p", data := .ptrary false true }] }
  == ["ptrary R.p: heaplike:Y requires unique:Y"]
-- card `ptrary-rest`: an xref over a unique:Y Ptrary is accepted, over a unique:N one not
#guard check { ctypes := [ { name := "E", fields := [{ name := "p_r", arg := "R", reftype := .Upptr }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ]
             , attrs := [{ ctype := "R", field := "p", data := .ptrary true false },
                         { ctype := "R", field := "p", data := .xref "true" "E.p_r" }] } == []
#guard check { ctypes := [ { name := "E", fields := [{ name := "p_r", arg := "R", reftype := .Upptr }] }
                         , { name := "R", fields := [{ name := "p", arg := "E", reftype := .Ptrary }] } ]
             , attrs := [{ ctype := "R", field := "p", data := .ptrary false false },
                         { ctype := "R", field := "p", data := .xref "true" "E.p_r" }] }
  == ["xref R.p: an xref over a unique:N Ptrary is not generated (the row has no membership flag)"]
-- an inline array whose minimum exceeds its maximum
#guard check { ctypes := [{ name := "R", fields := [{ name := "a", arg := "u32", reftype := .Inlary }] }]
             , attrs := [{ ctype := "R", field := "a", data := .inlary 3 2 }] }
  == ["inlary R.a: min 3 exceeds max 2"]
-- the layout sort: a root declared before the ctype it embeds is accepted once sorted
def r1Order : Db :=
  { ctypes := [ { name := "Rt", fields := [{ name := "g", arg := "G", reftype := .Inlary }] }
              , { name := "G", fields := [{ name := "x", arg := "u32", reftype := .Val }] } ]
    attrs := [{ ctype := "Rt", field := "g", data := .inlary 2 2 }] }
#guard check r1Order != []
#guard check r1Order.layoutSorted == []

end Examples

end Dmmeta
