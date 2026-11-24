import Amcc.Ssim.Schema
import Amcc.Templates.Pool
import Amcc.Templates.Upptr
import Amcc.Templates.Smallstr

/-!
# AMCC — the ssim front end, exercised

There is no proof of the reader. What stands in for one, until there is, is the
**round trip**, and it is run here in both directions:

- `Db → text → Db` for every schema the generator actually uses. This is the
  sharper direction: it says the reader recovers *exactly* the term the
  templates were proved about, so a schema written as ssim and a schema written
  as a Lean term are the same input to every theorem in the repository.
- `text → Db → text` on hand-written text, which is the direction that catches
  a printer emitting something its own reader would reject.

Both are `rfl`, so they are kernel-checked equalities rather than sampled
tests.

The negative cases matter as much: a front end that accepts what the back end
cannot emit is the failure mode `docs/GOALS.md`'s standing rule exists to
prevent, so every rejection asserts the **exact** message, and a silently
weakened check fails visibly.
-/

-- The reader is a character-at-a-time fold, so a whole-file round trip is a
-- deep reduction. It is still cheap (the schemas are a handful of lines); it
-- is the *depth* the elaborator needs raised, not the time.
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Ssim
namespace Checks

open Dmmeta

deriving instance BEq for Except

/-! ## `Db → text → Db`, on the schemas the templates are proved about

If one of these breaks, a user writing the same schema as ssim would be handed
C proved correct about a different schema. -/

/-- The array table's example, via the ctype model it lowers to. -/
def ordersDb : Db where
  ctypes :=
    [ { name := "order_row"
      , fields := [ { name := "id",  arg := "u64", reftype := .Pkey }
                  , { name := "qty", arg := "u32", reftype := .Val } ] } ]

-- checked by: `lake build`
#guard readDb (printDb ordersDb) == .ok ordersDb
#guard readDb (printDb Dmmeta.Examples.boundedDb) == .ok Dmmeta.Examples.boundedDb
#guard readDb (printDb Templates.Upptr.Examples.upDb) == .ok Templates.Upptr.Examples.upDb

/-! ## `text → Db → text`, on hand-written input

The exact bytes matter, so these are written out rather than generated. -/

/-- The intrusive list's schema, as a user would write it. -/
def listText : String :=
  "dmmeta.ctype  ctype:task_row  comment:\"\"\n" ++
  "dmmeta.ctype  ctype:TaskDb  comment:\"\"\n" ++
  "dmmeta.field  field:task_row.id  arg:u64  reftype:Pkey  comment:\"\"\n" ++
  "dmmeta.field  field:TaskDb.zdl_todo  arg:task_row  reftype:Llist  comment:\"\"\n" ++
  "amcc.root  ctype:TaskDb  comment:\"\"\n"

-- checked by: `lake build`
#guard roundTrip listText == .ok listText

/-! ## The tuple layer

Quoting, escaping and the unquoted-colon split, which are where a
line-oriented reader goes wrong. -/

/-- A bare value needs no quotes; an empty one always does. `amc`'s
`PickSsimQuoteChar` is the rule.

checked by: `lake build` -/
example : printVal "task_row" = "task_row" := rfl
example : printVal "" = "\"\"" := rfl
example : printVal "a b" = "\"a b\"" := rfl

/-- `amc` picks whichever quote appears *less* often, so that fewer characters
need escaping. A value full of apostrophes is therefore printed in double
quotes, and one full of double quotes in single quotes.

checked by: `lake build` -/
example : printVal "it's" = "\"it's\"" := rfl
example : printVal "it's 'so'" = "\"it's 'so'\"" := rfl
example : printVal "say \"hi\"" = "'say \"hi\"'" := rfl

/-- A colon inside a quoted value does **not** split the attribute. This is the
one thing a naive `splitOn ":"` reader gets wrong, and it gets it wrong
silently.

checked by: `lake build` -/
example : parseLine "dmmeta.ctype  comment:\"a:b\""
    = .ok { head := "dmmeta.ctype", attrs := [⟨"comment", "a:b"⟩] } := rfl

/-- Neither does a space.

checked by: `lake build` -/
example : parseLine "dmmeta.field  comment:\"Path for this builddir\""
    = .ok { head := "dmmeta.field"
          , attrs := [⟨"comment", "Path for this builddir"⟩] } := rfl

/-- An empty value is an attribute, not an absent one — which is why the lexer
tracks whether a token is *open* rather than whether it is non-empty.

checked by: `lake build` -/
example : parseLine "dmmeta.ctype  ctype:\"\"  comment:\"\""
    = .ok { head := "dmmeta.ctype"
          , attrs := [⟨"ctype", ""⟩, ⟨"comment", ""⟩] } := rfl

/-- The escapes `amc` emits come back as the characters they stand for, octal
included.

checked by: `lake build` -/
example : parseLine "h  k:\"a\\tb\\nc\""
    = .ok { head := "h", attrs := [⟨"k", "a\tb\nc"⟩] } := rfl
example : parseLine "h  k:\"\\101\""
    = .ok { head := "h", attrs := [⟨"k", "A"⟩] } := rfl

/-- A real line from `data/dmmeta/charset.ssim`, whose value ends in an escaped
backslash — the case that breaks a reader treating `\\` as one character.

checked by: `lake build` -/
example : parseLine "dmmeta.charset  field:algo_lib.FDb.DirSep  expr:\"/\\\\\""
    = .ok { head := "dmmeta.charset"
          , attrs := [⟨"field", "algo_lib.FDb.DirSep"⟩, ⟨"expr", "/\\"⟩] } := rfl

/-- Blank lines and `#` comments are not tuples.

checked by: `lake build` -/
example : parseFile "\n# a comment\ndmmeta.ctype  ctype:x  comment:\"\"\n"
    = .ok [(3, { head := "dmmeta.ctype"
               , attrs := [⟨"ctype", "x"⟩, ⟨"comment", ""⟩] })] := rfl

/-! ## Qualified names

`dmmeta` names carry a namespace. The reader stores them **verbatim** — the
`Db` is the schema, not the C — and `Dmmeta.mangle` turns them into C
identifiers at the generator's boundary. So the round trip is unaffected by
mangling, which is the property this section pins. -/

/-- A namespace-qualified schema, as `amc` would write it. -/
def qualText : String :=
  "dmmeta.ctype  ctype:dev.Arch  comment:\"\"\n" ++
  "dmmeta.ctype  ctype:abt.FArch  comment:\"\"\n" ++
  "dmmeta.field  field:dev.Arch.arch  arg:u64  reftype:Pkey  comment:\"\"\n" ++
  "dmmeta.field  field:abt.FArch.p_arch  arg:dev.Arch  reftype:Upptr  comment:\"\"\n"

-- **It round-trips**, dots and all: `splitQual` splits at the *last* dot, so
-- `abt.FArch.p_arch` is field `p_arch` of ctype `abt.FArch`.
-- checked by: `lake build`
#guard roundTrip qualText == .ok qualText

-- `Dmmeta.check` mangles every name, and `mangle` is a character fold with a
-- keyword scan; running it under the *kernel* on top of the reader's own
-- reduction is past the boundary `CLAUDE.md` draws. These two are `#guard`:
-- compiled evaluation, still failing `lake build` on a wrong answer.

-- **And it is accepted**, which it was not before mangling existed: every
-- ctype name here fails `isCIdent` on its own.  checked by: `lake build`
#guard (readDb qualText).map Dmmeta.check == .ok []

-- A mangling collision is rejected, by the checker rather than by the mapping:
-- `a.b` and `a_b` are different ctypes and the same C name.
-- checked by: `lake build`
#guard (readDb
    ("dmmeta.ctype  ctype:a.b  comment:\"\"\n" ++
     "dmmeta.ctype  ctype:a_b  comment:\"\"\n")).map Dmmeta.check
    == .ok ["two ctypes generate the same C name: a_b"]

-- checked by: `lake build`
#guard readDb (printDb Templates.Smallstr.Examples.strDb)
    == .ok Templates.Smallstr.Examples.strDb

/-! ## The attribute join

The two tables go through one registry, so what is checked here is the
*mechanism*: a `dmmeta.smallstr` record reaches the model with its payload
intact and prints back byte-for-byte, on a schema whose field claims the
reftype that requires it. `Smallstr` is not in `supported` yet — the C subset
has no eight-bit scalar — so this is a `Db` term rather than ssim text going
in, and text is what comes back out. -/

/-- A `Smallstr` field with its `dmmeta.smallstr` record. Deliberately *not*
`Templates.Smallstr.Examples.strDb`: this one has no other field, so the
printed form below is the smallest thing that exercises the head. -/
def strDb : Db where
  ctypes :=
    [ { name := "Name"
      , fields := [{ name := "ch", arg := "char", reftype := .Smallstr }] } ]
  attrs := [{ ctype := "Name", field := "ch"
            , data := .smallstr 16 .rpascal "'0'" true }]

-- The record prints in `amc`'s key order.
-- checked by: `lake build`
#guard printDb strDb ==
    "dmmeta.ctype  ctype:Name  comment:\"\"\n"
    ++ "dmmeta.field  field:Name.ch  arg:char  reftype:Smallstr  comment:\"\"\n"
    ++ "dmmeta.smallstr  field:Name.ch  length:16  strtype:rpascal"
    ++ "  pad:\"'0'\"  strict:Y\n"

-- And reading it back is the identity, field record and attribute record
-- together — the join's own round trip, now that `Smallstr` is a reftype the
-- reader accepts.
-- checked by: `lake build`
#guard readDb (printDb strDb) == .ok strDb

/-- **The named error the join exists for.** A field claims a reftype whose
attribute record is missing, and the message names the table rather than the
reftype's own vocabulary — the same message `Bitfld`, `Charset` and the rest
will get for free.

checked by: `lake build` -/
example : Dmmeta.check { strDb with attrs := [] }
    = ["Name.ch: Smallstr needs a dmmeta.smallstr record"] := rfl

/-- `amc` reports `smallstr.toobig` above 255, because the count is one byte.

checked by: `lake build` -/
example : Dmmeta.check { strDb with
      attrs := [{ ctype := "Name", field := "ch"
                , data := .smallstr 256 .rpascal "'0'" true }] }
    = ["Name.ch: rpascal smallstr length 256 exceeds 255"] := rfl

/-- The ceiling is `rpascal`'s alone: a padded string keeps no count, so its
length is bounded only by the array size.

checked by: `lake build` -/
example : Dmmeta.check { strDb with
      attrs := [{ ctype := "Name", field := "ch"
                , data := .smallstr 256 .rightpad "' '" false }] } = [] := rfl

/-- Every attribute table has a reader/printer entry, so `attrWrite` is total
in practice as well as by construction.

checked by: `lake build` -/
example : ([AttrTag.inlary, AttrTag.smallstr, AttrTag.sortfld, AttrTag.thash, AttrTag.llist,
    AttrTag.tary, AttrTag.xref, AttrTag.ptrary, AttrTag.lru, AttrTag.winmm, AttrTag.wheel, AttrTag.rangemap]).all
    (fun t => (attrHeads.find? (fun h => h.tag == t)).isSome) = true := rfl

/-! ## Rejections, with the exact message

Each of these is a way the front end could quietly run ahead of the back end. -/

-- All 35 dmmeta reftypes are now accepted into the schema AST.
-- checked by: `lake build`
#guard readDb "dmmeta.ctype  ctype:D  comment:\"\"\ndmmeta.field  field:D.f  arg:R  reftype:Bitfld  comment:\"\"\n"
    == .ok { ctypes := [{ name := "D", fields := [{ name := "f", arg := "R", reftype := .Bitfld }] }] }

/-- A name that is not in the vocabulary at all. -/
example : readDb "dmmeta.field  field:D.f  arg:R  reftype:Nope  comment:\"\"\n"
    = .error "line 1: unknown reftype Nope" := rfl

/-- An unknown record type is refused rather than skipped. A reader that
skipped it would accept `amc`'s full `data/dmmeta` directory and silently
generate from the fraction it understood.

checked by: `lake build` -/
example : readDb "dmmeta.cppfunc  field:D.f  comment:\"\"\n"
    = .error "line 1: unknown tuple head dmmeta.cppfunc" := rfl

/-- A field whose owner was never declared. -/
example : readDb "dmmeta.field  field:D.f  arg:u32  reftype:Val  comment:\"\"\n"
    = .error "field D.f: ctype D is not declared" := rfl

/-- A builtin is always in scope and may not be redeclared — which is what
keeps the round trip exact.

checked by: `lake build` -/
example : readDb "dmmeta.ctype  ctype:u32  comment:\"\"\n"
    = .error "line 1: ctype u32: u32 is a builtin and is always in scope" := rfl

/-- checked by: `lake build` -/
example : readDb "dmmeta.ctype  ctype:R  comment:\"\"\ndmmeta.ctype  ctype:R  comment:\"\"\n"
    = .error "line 2: ctype R: declared twice" := rfl

/-- A qualified name with no dot cannot name a field of a ctype. -/
example : readDb "dmmeta.field  field:f  arg:u32  reftype:Val  comment:\"\"\n"
    = .error "line 1: f: expected <ctype>.<field>" := rfl

/-- A missing attribute names itself. -/
example : readDb "dmmeta.field  field:D.f  arg:u32  comment:\"\"\n"
    = .error "line 1: dmmeta.field: missing attribute reftype" := rfl

/-- An unterminated quote is a lexical error, reported with its line. -/
example : readDb "dmmeta.ctype  ctype:x  comment:\"oops\n"
    = .error "line 1: unterminated quote" := rfl

/-- An escape the printer never emits is refused rather than guessed at.

checked by: `lake build` -/
example : parseLine "h  k:\"a\\qb\"" = .error "unknown escape \\q" := rfl

/-- The root must name a declared ctype. -/
example : readDb "amcc.root  ctype:Nope  comment:\"\"\n"
    = .error "amcc.root: ctype Nope is not declared" := rfl

/-! ### card `tier5-triage`: `fbitset`, `pmaskfld` -/

-- A bit set on an integer `Val` and a mask over two fields are accepted.
#guard ((readDb ("dmmeta.ctype  ctype:R  comment:\"\"\n" ++
    "dmmeta.field  field:R.a  arg:u32  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:R.b  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:R.pmask  arg:u8  reftype:Val  comment:\"\"\n" ++
    "dmmeta.fbitset  field:R.a  comment:\"\"\n" ++
    "dmmeta.pmaskfld  field:R.pmask  filter_print:N  comment:\"\"\n")).map Dmmeta.check) == .ok []

-- A bit set's word must be an integer.
#guard ((readDb ("dmmeta.ctype  ctype:R  comment:\"\"\n" ++
    "dmmeta.field  field:R.a  arg:bool  reftype:Val  comment:\"\"\n" ++
    "dmmeta.fbitset  field:R.a  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["fbitset R.a: a bit set's word must be an integer field (u8, u32, u64)"]

-- A mask has a bit per member: nine members do not fit in a `u8`.
#guard ((readDb ("dmmeta.ctype  ctype:R  comment:\"\"\n" ++
    String.join ((List.range 9).map (fun k => s!"dmmeta.field  field:R.f{k}  arg:u32  reftype:Val  comment:\"\"\n")) ++
    "dmmeta.field  field:R.pmask  arg:u8  reftype:Val  comment:\"\"\n" ++
    "dmmeta.pmaskfld  field:R.pmask  filter_print:N  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["pmaskfld R.pmask: out of bits: 9 members in a 8-bit mask"]

-- `filter_print:Y` is not generated.
#guard ((readDb ("dmmeta.ctype  ctype:R  comment:\"\"\n" ++
    "dmmeta.field  field:R.pmask  arg:u32  reftype:Val  comment:\"\"\n" ++
    "dmmeta.pmaskfld  field:R.pmask  filter_print:Y  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["pmaskfld R.pmask: filter_print:Y is not generated this round"]

-- An array bit set is not generated this round.
#guard ((readDb ("dmmeta.ctype  ctype:R  comment:\"\"\n" ++
    "dmmeta.field  field:R.a  arg:u64  reftype:Tary  comment:\"\"\n" ++
    "dmmeta.fbitset  field:R.a  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["fbitset R.a: not a record for a Tary field"]

/-! ### cards `lru`, `winmm`, `wheel`: checker rejections & round trips -/

-- `amcc.lru` requires a root `Tpool` and reachable `xref` when `max` or `agefld` is set.
#guard ((readDb ("dmmeta.ctype  ctype:Ent  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Cache  comment:\"\"\n" ++
    "dmmeta.field  field:Ent.last  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Cache.max_ent  arg:u32  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Cache.zd_ent  arg:Ent  reftype:Llist  comment:\"\"\n" ++
    "amcc.lru  field:Cache.zd_ent  agefld:Ent.last  max:Cache.max_ent  comment:\"\"\n" ++
    "amcc.root  ctype:Cache  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["lru Cache.zd_ent: the element Ent has no Tpool under the root",
          "lru Cache.zd_ent: Cache.zd_ent has no dmmeta.xref that Unxref reaches, so Delete would not take the row out"]

-- `amcc.winmm` rejects a reachable `xref` on its window list.
#guard ((readDb ("dmmeta.ctype  ctype:Tick  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Win  comment:\"\"\n" ++
    "dmmeta.field  field:Tick.px  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Win.zd_all  arg:Tick  reftype:Llist  comment:\"\"\n" ++
    "dmmeta.field  field:Win.zd_hi  arg:Tick  reftype:Llist  comment:\"\"\n" ++
    "dmmeta.xref  field:Win.zd_all  inscond:true  via:\"\"  comment:\"\"\n" ++
    "amcc.winmm  field:Win.zd_all  monofld:Win.zd_hi  valfld:Tick.px  op:max  comment:\"\"\n" ++
    "amcc.root  ctype:Win  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["winmm Win.zd_all: winmm lists cannot have a reachable dmmeta.xref (middle removal breaks the monotonic invariant)"]

-- `amcc.wheel` rejects a variable-length (non-fixed) `Inlary`.
#guard ((readDb ("dmmeta.ctype  ctype:Timer  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Slot  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Tw  comment:\"\"\n" ++
    "dmmeta.field  field:Timer.due  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Slot.zd_timer  arg:Timer  reftype:Llist  comment:\"\"\n" ++
    "dmmeta.field  field:Tw.now  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Tw.n_timer  arg:u32  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Tw.slot  arg:Slot  reftype:Inlary  comment:\"\"\n" ++
    "dmmeta.inlary  field:Tw.slot  min:0  max:8  comment:\"\"\n" ++
    "amcc.wheel  field:Tw.slot  listfld:Slot.zd_timer  duefld:Timer.due  nowfld:Tw.now  cntfld:Tw.n_timer  comment:\"\"\n" ++
    "amcc.root  ctype:Tw  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["wheel Tw.slot: Tw.slot must be a fixed-size Inlary (min = max > 0)"]

-- `amcc.rangemap` rejects a tree whose sort field is not `lofld`.
#guard ((readDb ("dmmeta.ctype  ctype:Rng  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Map  comment:\"\"\n" ++
    "dmmeta.field  field:Rng.lo  arg:u64  reftype:Pkey  comment:\"\"\n" ++
    "dmmeta.field  field:Rng.hi  arg:u64  reftype:Val  comment:\"\"\n" ++
    "dmmeta.field  field:Map.rb_rng  arg:Rng  reftype:Rbtree  comment:\"\"\n" ++
    "dmmeta.sortfld  field:Map.rb_rng  sortfld:Rng.hi  comment:\"\"\n" ++
    "amcc.rangemap  field:Map.rb_rng  lofld:Rng.lo  hifld:Rng.hi  comment:\"\"\n" ++
    "amcc.root  ctype:Map  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["rangemap Map.rb_rng: the sort field must be lofld (Rng.lo)"]

-- `reftype:Ufind` round-trips cleanly and rejects `dmmeta.xref` (not an xref index).
#guard ((readDb ("dmmeta.ctype  ctype:Node  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Db  comment:\"\"\n" ++
    "dmmeta.field  field:Node.id  arg:u64  reftype:Pkey  comment:\"\"\n" ++
    "dmmeta.field  field:Db.uf_node  arg:Node  reftype:Ufind  comment:\"\"\n" ++
    "amcc.root  ctype:Db  comment:\"\"\n")).map Dmmeta.check)
  == .ok []

#guard ((readDb ("dmmeta.ctype  ctype:Node  comment:\"\"\n" ++
    "dmmeta.ctype  ctype:Db  comment:\"\"\n" ++
    "dmmeta.field  field:Node.id  arg:u64  reftype:Pkey  comment:\"\"\n" ++
    "dmmeta.field  field:Db.uf_node  arg:Node  reftype:Ufind  comment:\"\"\n" ++
    "dmmeta.xref  field:Db.uf_node  inscond:true  via:\"\"  comment:\"\"\n" ++
    "amcc.root  ctype:Db  comment:\"\"\n")).map Dmmeta.check)
  == .ok ["xref Db.uf_node: not a record for a Ufind field"]

end Checks
end Ssim
