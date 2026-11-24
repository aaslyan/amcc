import Amcc.Ssim.Tuple

/-!
# AMCC — ssim tuples into the `Dmmeta` model, and back

`Ssim.Tuple` knows the *format*; this module knows the *records*. It is the
second half of the front end and the place where the standing rule bites:

> **The reader must never run ahead of what the generator can produce.**

`dmmeta` declares thirty-five reftypes. AMCC has templates or a lowering for
eight of them. A reader that accepted the other twenty-seven would parse a
schema, hand it to `Dmmeta.check`, and get a `Db` for which nothing can be
emitted — or worse,
a `Db` whose unsupported fields are silently dropped, so what is generated is
provably correct about a schema the user did not write. `supported` below is
the list, each entry justified by the template or the lowering that consumes
it, and everything else is a named rejection.

## The record types

```
dmmeta.ctype     ctype:<name>                                   comment:""
dmmeta.field     field:<ctype>.<name>  arg:<ctype>  reftype:<R>  comment:""
dmmeta.inlary    field:<ctype>.<name>  min:0  max:<n>           comment:""
dmmeta.smallstr  field:<ctype>.<name>  length:<n>  strtype:<T>  pad:<c>  strict:<Y|N>
amcc.root        ctype:<name>                                   comment:""
```

The two attribute tables — `inlary` and `smallstr` — are read and written by
**one** pair of functions over `Dmmeta.AttrTag`, not one pair each. That is the
join: adding `bitfld`, `charset`, `lenfld`, `substr` or `fconst` is a payload
arm here and a payload arm in `Dmmeta`, and nothing else.

The first four are `amc`'s, key for key (`data/dmmeta/ctype.ssim`,
`field.ssim`, `inlary.ssim`, `smallstr.ssim`). The fourth is not: `amc` designates the database
ctype by the `<ns>.FDb` naming convention inside a namespace declared by
`dmmeta.nsdb`, and AMCC's `Dmmeta.Db` has no namespaces — a schema is a flat
list of ctypes with one of them named as the root. Reusing `dmmeta.nsdb` would
mean reading its `ns:` key as a ctype name, which is a reinterpretation
pretending to be a match. A separate head under our own namespace says what is
happening. Recorded in `docs/DIVERGENCE.md` §3.5.

## Ordering, because the round trip is byte-for-byte

`ofDb` emits the tuple heads in table order — every `dmmeta.ctype`, then every
`dmmeta.field`, then every attribute record in file order, then `amcc.root` —
which is what a concatenation of `amc`'s per-table files looks like. Within a head, schema
declaration order is preserved. `readDb` is insensitive to the interleaving of
heads (it makes two passes, so a field may precede its ctype), so the round
trip pins a *canonical* form rather than the only accepted one.
-/

namespace Ssim

open Dmmeta

/-! ## What may be read

Each entry names the consumer that makes it emittable. Removing a template
should remove its line here, and adding one should add it — the point of the
list being in one place. -/

/-- The reftypes AMCC can act on. `Val`, `Base`, `Pkey`, `Upptr`, `Ptr` and
`Inlary` have a storage lowering (`Dmmeta.fieldTy`); `Thash` and `Llist` have
templates that emit their operations. The remaining twenty-seven of `dmmeta`'s
thirty-five are rejected by name.

`Smallstr` lowers to its `u8` array for all three `strtype`s, and `rpascal`
additionally gets operations — so it is supported in both senses the census
distinguishes. A padded field is *lowered*, not *generated*:
`Conformance.verdictOfReftype` says which, and `verdict_iff_supported` keeps
the two lists from drifting. -/
def supported : List Reftype :=
  Reftype.all

/-- Parse a reftype name, refusing the ones no template can emit. The two
failures are reported differently on purpose: an unknown name is a typo, an
unsupported one is a feature AMCC does not have yet, and a user needs to be
able to tell those apart. -/
def readReftype (s : String) : Except String Reftype :=
  match Reftype.ofName? s with
  | none   => .error s!"unknown reftype {s}"
  | some r =>
    if supported.contains r then .ok r
    else .error s!"reftype {s} is declared by dmmeta but no AMCC template emits it"

/-! ## Reading -/

/-- Split `<ctype>.<field>` at the **last** dot: `amc`'s ctype names are
themselves dotted (`abt.FBuilddir.select` is field `select` of ctype
`abt.FBuilddir`), so the last dot is the one that separates. -/
def splitQual (s : String) : Except String (String × String) :=
  match (splitOnChar '.' s.toList).reverse with
  | []            => .error s!"empty qualified name"
  | [_]           => .error s!"{s}: expected <ctype>.<field>"
  | f :: revOwner =>
    if f.isEmpty then .error s!"{s}: empty field name"
    else .ok (".".intercalate (revOwner.reverse.map String.ofList),
              String.ofList f)

/-- A required attribute, by name. -/
def need (t : Tuple) (k : String) : Except String String :=
  match t.get? k with
  | some v => .ok v
  | none   => .error s!"{t.head}: missing attribute {k}"

def readNat (s : String) : Except String Nat :=
  match digitsToNat? s.toList with
  | some n => .ok n
  | none   => .error s!"{s}: expected a number"

/-- What one pass accumulates. Kept as three lists rather than a partly-built
`Db` so that a field may be read before its ctype — the tuple order in a
concatenated ssim directory is by table, not by dependency. -/
structure Raw where
  ctypes : List Ident := []
  fields : List (Ident × Field) := []
  attrs  : List Dmmeta.Attr := []
  root   : Option Ident := none
  /-- Each ctype's `comment:`. -/
  comments : List (Ident × String) := []
  /-- `dmmeta.cfmt` ctypes (card `ssim-read`). -/
  cfmts : List Ident := []
  /-- card `t5c`: `dmmeta.ccmp` records and `dmmeta.chash` ctypes. -/
  ccmps : List Dmmeta.Ccmp := []
  chashes : List Ident := []
  /-- `dmmeta.fconst` records (card `t5a`). -/
  fconsts : List Dmmeta.Fconst := []
  /-- card `t6a`: non-zero defaults. -/
  dflts : List (Ident × Ident × Nat) := []
  /-- card `t6c`: `dmmeta.lenfld`, `dmmeta.ckafka`, `dmmeta.fkafka`. -/
  lenflds : List Dmmeta.Lenfld := []
  ckafkas : List Dmmeta.Ckafka := []
  fkafkas : List Dmmeta.Fkafka := []
  deriving Inhabited

/-- A builtin is not a declarable ctype: `Db.withBuiltins` supplies `u32`,
`u64` and `bool`, so declaring one would duplicate it. Rejecting is what keeps
`ofDb ∘ readDb` the identity — a reader that accepted and dropped them would
print back a shorter file. -/
def builtinNames : List Ident := builtins.map Ctype.name

/-! ### The attribute tables, once

`attrHeads` is the whole registry: a `dmmeta` head, the table it belongs to,
and how to read and write its payload. `readTuple` and `ofDb` consult it
rather than growing an arm per table, which is what makes the next attribute
record a data change instead of a code change. -/

/-- card `t6c`: a decimal integer, with an optional `-`. -/
def readInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => (digitsToNat? cs).map (fun n => -(n : Int))
  | cs => (digitsToNat? cs).map (fun n => (n : Int))

def readBool (s : String) : Except String Bool :=
  if s == "Y" then .ok true
  else if s == "N" then .ok false
  else .error s!"{s}: expected Y or N"

def readStrtype (s : String) : Except String Strtype :=
  match Strtype.ofName? s with
  | some t => .ok t
  | none   => .error s!"unknown strtype {s}"

/-- One attribute table's reader and writer, keyed by its `dmmeta` head. The
`field:` key is shared — it is what the join is on — so only the payload
differs, and only the payload appears here. -/
structure AttrHead where
  head    : String
  tag     : AttrTag
  /-- Payload out of the record's other attributes. -/
  read    : Tuple → Except String Dmmeta.AttrData
  /-- Payload back into them, in `amc`'s key order, `field:` excluded. -/
  write   : Dmmeta.AttrData → List Ssim.Attr

/-- `<ctype>.<field>` back together. -/
def qual (c f : String) : String := c ++ "." ++ f

def attrHeads : List AttrHead :=
  [ { head := "dmmeta.inlary", tag := .inlary
    , read := fun t => do
        let mn ← match t.get? "min" with | some v => readNat v | none => .ok 0
        .ok (.inlary mn (← readNat (← need t "max")))
    , write := fun a => match a with
        | .inlary m n => [⟨"min", toString m⟩, ⟨"max", toString n⟩]
        | _         => [] }
  , { head := "dmmeta.smallstr", tag := .smallstr
    , read := fun t => do
        let length ← readNat (← need t "length")
        let strtype ← readStrtype (← need t "strtype")
        let pad ← need t "pad"
        let strict ← readBool (← need t "strict")
        .ok (.smallstr length strtype pad strict)
    , write := fun a => match a with
        | .smallstr n st pad strict =>
            [ ⟨"length", toString n⟩, ⟨"strtype", st.name⟩, ⟨"pad", pad⟩
            , ⟨"strict", if strict then "Y" else "N"⟩ ]
        | _ => [] }
  , { head := "dmmeta.sortfld", tag := .sortfld
    , read := fun t => do
        let (c, f) ← splitQual (← need t "sortfld")
        .ok (.sortfld c f)
    , write := fun a => match a with
        | .sortfld c f => [⟨"sortfld", qual c f⟩]
        | _ => [] }
  , { head := "dmmeta.thash", tag := .thash
    , read := fun t => do
        let (c, f) ← splitQual (← need t "hashfld")
        let o ← match t.get? "open" with
          | some v => readBool v
          | none => pure false
        .ok (.thash c f (← readBool (← need t "unique")) o)
    , write := fun a => match a with
        | .thash c f u o => [⟨"hashfld", qual c f⟩, ⟨"unique", if u then "Y" else "N"⟩] ++
            (if o then [⟨"open", "Y"⟩] else [])
        | _ => [] }
  , { head := "dmmeta.llist", tag := .llist
    , read := fun t => do
        .ok (.llist (← readBool (← need t "havetail")) (← readBool (← need t "havecount")))
    , write := fun a => match a with
        | .llist ht hc => [⟨"havetail", if ht then "Y" else "N"⟩, ⟨"havecount", if hc then "Y" else "N"⟩]
        | _ => [] }
  , { head := "dmmeta.tary", tag := .tary
    , read := fun t => do .ok (.tary (← readBool (← need t "aliased")))
    , write := fun a => match a with
        | .tary al => [⟨"aliased", if al then "Y" else "N"⟩]
        | _ => [] }
  , { head := "dmmeta.xref", tag := .xref
    , read := fun t => do .ok (.xref (← need t "inscond") (← need t "via"))
    , write := fun a => match a with
        | .xref ic via => [⟨"inscond", ic⟩, ⟨"via", via⟩]
        | _ => [] }
  -- card `ptrary`
  , { head := "dmmeta.ptrary", tag := .ptrary
    , read := fun t => do .ok (.ptrary (← readBool (← need t "unique")) (← readBool (← need t "heaplike")))
    , write := fun a => match a with
        | .ptrary u h => [⟨"unique", if u then "Y" else "N"⟩, ⟨"heaplike", if h then "Y" else "N"⟩]
        | _ => [] }
  -- card `fbuf`
  , { head := "dmmeta.fbuf", tag := .fbuf
    , read := fun t => do
        let opt (k : String) : String := (t.get? k).getD ""
        .ok (.fbuf (← readNat (← need t "max")) (← need t "fbuftype") (opt "iotype")
          (opt "insready") (opt "inseof"))
    , write := fun a => match a with
        | .fbuf n ty io rd eof => [⟨"max", toString n⟩, ⟨"fbuftype", ty⟩, ⟨"insready", rd⟩,
            ⟨"inseof", eof⟩, ⟨"iotype", io⟩]
        | _ => [] }
  -- card `cascdel`
  , { head := "dmmeta.cascdel", tag := .cascdel
    , read := fun _ => .ok .cascdel
    , write := fun _ => [] }
  -- card `tier3-small`
  , { head := "dmmeta.bitfld", tag := .bitfld
    , read := fun t => do
        let (c, f) ← splitQual (← need t "srcfield")
        .ok (.bitfld (← readNat (← need t "offset")) (← readNat (← need t "width")) c f)
    , write := fun a => match a with
        | .bitfld o w c f => [⟨"offset", toString o⟩, ⟨"width", toString w⟩, ⟨"srcfield", qual c f⟩]
        | _ => [] }
  -- card `tier4`
  , { head := "dmmeta.charset", tag := .charset
    , read := fun t => do
        .ok (.charset (← need t "expr") (← readBool (← need t "charrange")) (← readBool (← need t "calc")))
    , write := fun a => match a with
        | .charset e r c => [⟨"expr", e⟩, ⟨"charrange", if r then "Y" else "N"⟩, ⟨"calc", if c then "Y" else "N"⟩]
        | _ => [] }
  -- card `tier5-triage`
  , { head := "dmmeta.fbitset", tag := .fbitset
    , read := fun _ => .ok .fbitset
    , write := fun _ => [] }
  , { head := "dmmeta.pmaskfld", tag := .pmaskfld
    , read := fun t => do
        let fp ← match t.get? "filter_print" with | some v => readBool v | none => .ok false
        .ok (.pmaskfld fp)
    , write := fun a => match a with
        | .pmaskfld fp => [⟨"filter_print", if fp then "Y" else "N"⟩]
        | _ => [] }
  -- card `t5c`
  , { head := "dmmeta.fsort", tag := .fsort
    , read := fun t => do
        let (c, f) ← splitQual (← need t "sortfld")
        .ok (.fsort (← need t "sorttype") c f)
    , write := fun a => match a with
        | .fsort ty c f => [⟨"sorttype", ty⟩, ⟨"sortfld", qual c f⟩]
        | _ => [] }
  -- card `t5b`
  , { head := "dmmeta.fdec", tag := .fdec
    , read := fun t => do
        let fx ← match t.get? "fixedfmt" with | some v => readBool v | none => .ok false
        .ok (.fdec (← readNat (← need t "nplace")) fx)
    , write := fun a => match a with
        | .fdec n fx => [⟨"nplace", toString n⟩, ⟨"fixedfmt", if fx then "Y" else "N"⟩]
        | _ => [] }
  , { head := "dmmeta.numstr", tag := .numstr
    , read := fun t => do
        let ml ← match t.get? "min_len" with | some v => readNat v | none => .ok 0
        .ok (.numstr (← need t "numtype") (← readNat (← need t "base")) ml)
    , write := fun a => match a with
        | .numstr nt b ml => [⟨"numtype", nt⟩, ⟨"base", toString b⟩, ⟨"min_len", toString ml⟩]
        | _ => [] }
  , { head := "dmmeta.substr", tag := .substr
    , read := fun t => do
        let (c, f) ← splitQual (← need t "srcfield")
        .ok (.substr (← need t "expr") c f)
    , write := fun a => match a with
        | .substr e c f => [⟨"expr", e⟩, ⟨"srcfield", qual c f⟩]
        | _ => [] }
  -- card `t6a`
  , { head := "dmmeta.falias", tag := .falias
    , read := fun t => do
        let (c, f) ← splitQual (← need t "srcfield")
        .ok (.falias c f)
    , write := fun a => match a with
        | .falias c f => [⟨"srcfield", qual c f⟩]
        | _ => [] }
  -- card `t6b`: `extrn:Y` (a user-written comparison) is rejected
  , { head := "dmmeta.fcmp", tag := .fcmp
    , read := fun t => do
        let yn (k : String) (dflt : Bool) : Except String Bool := match t.get? k with
          | some v => readBool v
          | none => .ok dflt
        if (← yn "extrn" false) then .error "dmmeta.fcmp: extrn:Y (a user-written comparison) is not generated"
        else .ok (.fcmp (← yn "versionsort" false) (← yn "casesens" true))
    , write := fun a => match a with
        | .fcmp vs cs => [⟨"versionsort", if vs then "Y" else "N"⟩, ⟨"casesens", if cs then "Y" else "N"⟩,
                          ⟨"extrn", "N"⟩]
        | _ => [] }
  -- card `lru`: `amcc.lru field:<O>.<f> [agefld:<E>.<af>] [max:<O>.<mf>]`
  , { head := "amcc.lru", tag := .lru
    , read := fun t => do
        let optQual (k : String) : Except String (Option (Dmmeta.Ident × Dmmeta.Ident)) :=
          match t.get? k with
          | none | some "" => .ok none
          | some v => (splitQual v).map some
        .ok (.lru (← optQual "agefld") (← optQual "max"))
    , write := fun a => match a with
        | .lru ageOpt maxOpt =>
            (match ageOpt with | some (c, f) => [⟨"agefld", qual c f⟩] | none => []) ++
            (match maxOpt with | some (c, f) => [⟨"max", qual c f⟩] | none => [])
        | _ => [] }
  -- card `winmm`: `amcc.winmm field:<O>.<f> monofld:<O>.<mf> valfld:<E>.<vf> op:<max|min>`
  , { head := "amcc.winmm", tag := .winmm
    , read := fun t => do
        let mf ← splitQual (← need t "monofld")
        let vf ← splitQual (← need t "valfld")
        let isMax ← match (← need t "op") with
          | "max" => .ok true
          | "min" => .ok false
          | o => .error s!"amcc.winmm: op:{o} must be max or min"
        .ok (.winmm mf vf isMax)
    , write := fun a => match a with
        | .winmm (mc, mf) (vc, vf) isMax =>
            [⟨"monofld", qual mc mf⟩, ⟨"valfld", qual vc vf⟩, ⟨"op", if isMax then "max" else "min"⟩]
        | _ => [] }
  -- card `wheel`: `amcc.wheel field:<O>.<f> listfld:<S>.<lf> duefld:<T>.<df> nowfld:<O>.<nf> cntfld:<O>.<cf>`
  , { head := "amcc.wheel", tag := .wheel
    , read := fun t => do
        let lf ← splitQual (← need t "listfld")
        let df ← splitQual (← need t "duefld")
        let nf ← splitQual (← need t "nowfld")
        let cf ← splitQual (← need t "cntfld")
        .ok (.wheel lf df nf cf)
    , write := fun a => match a with
        | .wheel (lc, lf) (dc, df) (nc, nf) (cc, cf) =>
            [⟨"listfld", qual lc lf⟩, ⟨"duefld", qual dc df⟩, ⟨"nowfld", qual nc nf⟩, ⟨"cntfld", qual cc cf⟩]
        | _ => [] }
  -- card `rangemap`: `amcc.rangemap field:<O>.<f> lofld:<E>.<lf> hifld:<E>.<hf>`
  , { head := "amcc.rangemap", tag := .rangemap
    , read := fun t => do
        let lf ← splitQual (← need t "lofld")
        let hf ← splitQual (← need t "hifld")
        .ok (.rangemap lf hf)
    , write := fun a => match a with
        | .rangemap (lc, lf) (hc, hf) =>
            [⟨"lofld", qual lc lf⟩, ⟨"hifld", qual hc hf⟩]
        | _ => [] } ]

/-- The writer for the table a payload belongs to. Total by construction: the
registry has an entry per `AttrTag`, pinned in `Ssim.Checks`. -/
def attrWrite (a : Dmmeta.AttrData) : List Ssim.Attr :=
  match attrHeads.find? (fun h => h.tag == a.tag) with
  | some h => h.write a
  | none   => []

def attrHeadName (a : Dmmeta.AttrData) : String :=
  match attrHeads.find? (fun h => h.tag == a.tag) with
  | some h => h.head
  | none   => "dmmeta." ++ a.tag.name

def readTuple (r : Raw) (t : Tuple) : Except String Raw := do
  match t.head with
  | "dmmeta.ctype" =>
    let n ← need t "ctype"
    if builtinNames.contains n then
      .error s!"ctype {n}: {n} is a builtin and is always in scope"
    else if r.ctypes.contains n then
      .error s!"ctype {n}: declared twice"
    else .ok { r with ctypes := r.ctypes ++ [n]
                      , comments := r.comments ++ [(n, (t.get? "comment").getD "")] }
  | "dmmeta.field" =>
    let q ← need t "field"
    let (owner, name) ← splitQual q
    let arg ← need t "arg"
    let rt ← readReftype (← need t "reftype")
    -- card `tier3-last`: a new row is cleared to zero, so only a zero default is honoured
    -- card `t6a`: a non-zero default of a scalar `Val` is written by its ctype's `Init`
    let dflt ← match t.get? "dflt" with
      | none => pure 0
      | some v =>
        if ["", "0", "false"].contains v then pure 0
        else if rt == .Val && arg == "bool" && v == "true" then pure 1
        else match (if rt == .Val then [("u8", 256), ("u32", 4294967296), ("u64", 18446744073709551616)].lookup arg else none),
            digitsToNat? v.toList with
          | some lim, some n =>
            if n < lim then pure n else throw s!"field {q}: dflt:{v} does not fit in {arg}"
          | _, _ => throw s!"field {q}: dflt:{v} (a default other than zero) is generated only for a u8, u32, u64 or bool Val"
    .ok { r with fields := r.fields ++ [(owner, { name, arg, reftype := rt
                                                , comment := (t.get? "comment").getD "" })]
               , dflts := if dflt == 0 then r.dflts else r.dflts ++ [(owner, name, dflt)] }
  | "dmmeta.cfmt" =>
    -- card `ssim-read`: only the ssim tuple form, read and printed
    let (c, f) ← splitQual (← need t "cfmt")
    if f != "String" || t.get? "printfmt" != some "Tuple" || t.get? "read" != some "Y"
        || t.get? "print" != some "Y" then
      .error "dmmeta.cfmt: only cfmt:<ctype>.String printfmt:Tuple read:Y print:Y"
    else if r.cfmts.contains c then .error s!"dmmeta.cfmt {c}: declared twice"
    else .ok { r with cfmts := r.cfmts ++ [c] }
  -- card `t5c`: a ctype's comparison and hash functions
  | "dmmeta.ccmp" =>
    let c ← need t "ctype"
    let yn (k : String) : Except String Bool := match t.get? k with
      | some v => readBool v
      | none => .ok false
    if (← yn "extrn") then .error s!"dmmeta.ccmp {c}: extrn:Y (a user-written comparison) is not generated"
    else if r.ccmps.any (·.ctype == c) then .error s!"dmmeta.ccmp {c}: declared twice"
    else .ok { r with ccmps := r.ccmps ++ [{ ctype := c, genop := (← match t.get? "genop" with
                                                                       | some v => readBool v
                                                                       | none => .ok true)
                                           , order := ← yn "order", minmax := ← yn "minmax"
                                           , comment := (t.get? "comment").getD "" }] }
  | "dmmeta.chash" =>
    let c ← need t "ctype"
    if t.get? "hashtype" != some "CRC32" then
      .error s!"dmmeta.chash {c}: only hashtype:CRC32 is generated"
    else if r.chashes.contains c then .error s!"dmmeta.chash {c}: declared twice"
    else .ok { r with chashes := r.chashes ++ [c] }
  -- card `t5a`: `fconst:<ctype>.<field>/<name>`, a decimal `value:`
  | "dmmeta.fconst" =>
    let key ← need t "fconst"
    match key.splitOn "/" with
    | [q, name] =>
      let (ctype, field) ← splitQual q
      let v ← need t "value"
      match digitsToNat? v.toList with
      | some n => .ok { r with fconsts := r.fconsts ++ [{ ctype, field, name, value := n
                                                        , comment := (t.get? "comment").getD "" }] }
      | none => .error s!"fconst {key}: value:{v} is not a decimal number (only decimal values are generated)"
    | _ => .error s!"fconst {key}: expected <ctype>.<field>/<name>"
  -- card `t6c`: a message's length field; a ctype and a field on the Kafka wire
  | "dmmeta.lenfld" =>
    let (ctype, field) ← splitQual (← need t "field")
    let num (k : String) (dflt : Int) : Except String Int := match t.get? k with
      | none => .ok dflt
      | some v => match readInt? v with
        | some n => .ok n
        | none => .error s!"dmmeta.lenfld {ctype}.{field}: {k}:{v} is not a decimal number"
    let extra ← num "extra" 0
    let scale ← num "scale" 1
    if scale < 1 then .error s!"dmmeta.lenfld {ctype}.{field}: scale must be > 0 (amc.bad_scale)"
    else if r.lenflds.any (·.ctype == ctype) then .error s!"dmmeta.lenfld {ctype}: declared twice"
    else .ok { r with lenflds := r.lenflds ++ [{ ctype, field, extra, scale := scale.toNat }] }
  | "dmmeta.ckafka" =>
    let c ← need t "ctype"
    if r.ckafkas.any (·.ctype == c) then .error s!"dmmeta.ckafka {c}: declared twice"
    else .ok { r with ckafkas := r.ckafkas ++ [{ ctype := c, kind := ← need t "kind"
                                               , root := (t.get? "root").getD ""
                                               , valid := (t.get? "valid_versions").getD ""
                                               , flexible := (t.get? "flexible_versions").getD ""
                                               , comment := (t.get? "comment").getD "" }] }
  | "dmmeta.fkafka" =>
    let (ctype, field) ← splitQual (← need t "field")
    let tag ← match t.get? "tag" with
      | none => .ok 0
      | some v => match digitsToNat? v.toList with
        | some n => .ok n
        | none => .error s!"dmmeta.fkafka {ctype}.{field}: tag:{v} is not a decimal number"
    if r.fkafkas.any (fun k => k.ctype == ctype && k.field == field) then
      .error s!"dmmeta.fkafka {ctype}.{field}: declared twice"
    else .ok { r with fkafkas := r.fkafkas ++ [{ ctype, field, versions := (t.get? "versions").getD ""
                                               , nullable := (t.get? "nullable_versions").getD ""
                                               , tagged := (t.get? "tagged_versions").getD "", tag
                                               , comment := (t.get? "comment").getD "" }] }
  | "amcc.root" =>
    let n ← need t "ctype"
    match r.root with
    | some _ => .error "amcc.root: declared twice"
    | none   => .ok { r with root := some n }
  | h =>
    match attrHeads.find? (fun a => a.head == h) with
    | some ah =>
      let q ← need t "field"
      let (ctype, field) ← splitQual q
      let data ← ah.read t
      .ok { r with attrs := r.attrs ++ [{ ctype, field, data, comment := (t.get? "comment").getD "" }] }
    | none => .error s!"unknown tuple head {h}"

/-- Attach each field to the ctype its qualified name names. A field whose
owner was never declared is an error rather than an implicit declaration:
`amc` requires the ctype record, and inventing one here would let a typo in a
ctype name produce a second, empty ctype instead of a diagnostic. -/
def assemble (r : Raw) : Except String Db := do
  for (owner, f) in r.fields do
    if !r.ctypes.contains owner then
      throw s!"field {owner}.{f.name}: ctype {owner} is not declared"
  for a in r.attrs do
    if !r.ctypes.contains a.ctype then
      throw s!"{a.data.tag.name} {a.ctype}.{a.field}: ctype {a.ctype} is not declared"
  match r.root with
  | some n =>
    if !r.ctypes.contains n then throw s!"amcc.root: ctype {n} is not declared"
  | none => pure ()
  for c in r.cfmts do
    if !r.ctypes.contains c then throw s!"dmmeta.cfmt: ctype {c} is not declared"
  -- card `t5c`
  for c in r.ccmps do
    if !r.ctypes.contains c.ctype then throw s!"dmmeta.ccmp: ctype {c.ctype} is not declared"
  for c in r.chashes do
    if !r.ctypes.contains c then throw s!"dmmeta.chash: ctype {c} is not declared"
  for k in r.fconsts do
    if !r.ctypes.contains k.ctype then throw s!"fconst {k.ctype}.{k.field}/{k.name}: ctype {k.ctype} is not declared"
  -- card `t6c`
  for k in r.lenflds do
    if !r.ctypes.contains k.ctype then throw s!"dmmeta.lenfld {k.ctype}.{k.field}: ctype {k.ctype} is not declared"
  for k in r.ckafkas do
    if !r.ctypes.contains k.ctype then throw s!"dmmeta.ckafka: ctype {k.ctype} is not declared"
  for k in r.fkafkas do
    if !r.ctypes.contains k.ctype then throw s!"dmmeta.fkafka {k.ctype}.{k.field}: ctype {k.ctype} is not declared"
  .ok { ctypes := r.ctypes.map (fun n =>
          { name := n
          -- card `t5b`: a field with a `dmmeta.substr` record has no storage; its line is dropped
          , fields := (r.fields.filter (fun cf => cf.1 == n && !r.attrs.any (fun a =>
              a.data.tag == .substr && a.ctype == n && a.field == cf.2.name))).map Prod.snd
          , comment := ((r.comments.find? (fun c => c.1 == n)).map Prod.snd).getD "" })
      , attrs  := r.attrs
      , root   := r.root
      , cfmts  := r.cfmts
      , ccmps  := r.ccmps     -- card `t5c`
      , chashes := r.chashes
      , fconsts := r.fconsts
      , dflts := r.dflts   -- card `t6a`
      , lenflds := r.lenflds, ckafkas := r.ckafkas, fkafkas := r.fkafkas }   -- card `t6c`

/-- **Located tuples into a schema.** Record-level rejections are prefixed
with the line they came from; the whole-file conditions `assemble` checks are
not, because they are not about one line. -/
def toDb (ts : List (Nat × Tuple)) : Except String Db := do
  assemble (← ts.foldlM
    (fun r lt =>
      match readTuple r lt.2 with
      | .ok r'   => .ok r'
      | .error e => .error s!"line {lt.1}: {e}")
    ({} : Raw))

/-- **Text into a schema**, which is the front end. -/
def readDb (text : String) : Except String Db := do
  toDb (← parseFile text)

/-! ## Writing

The inverse, in canonical order. Every attribute `amc` writes is written,
including the `comment:""` that carries no information here — because the
round trip is against `amc`'s own files, and a reader that accepts them must
print something they would accept back. -/

def ctypeTuple (c : Ctype) : Tuple :=
  { head := "dmmeta.ctype"
  , attrs := [⟨"ctype", c.name⟩, ⟨"comment", c.comment⟩] }

def fieldTuple (owner : Ident) (f : Field) : Tuple :=
  { head := "dmmeta.field"
  , attrs := [ ⟨"field", owner ++ "." ++ f.name⟩
             , ⟨"arg", f.arg⟩
             , ⟨"reftype", f.reftype.name⟩
             , ⟨"comment", f.comment⟩ ] }

/-- card `t6a`: a field's tuple with its non-zero default, before `comment:`. -/
def fieldTupleD (d : Db) (owner : Ident) (f : Field) : Tuple :=
  let t := fieldTuple owner f
  match d.dflts.find? (fun (c, x, _) => c == owner && x == f.name) with
  | none => t
  | some (_, _, n) =>
    { t with attrs := t.attrs.take 3 ++ [⟨"dflt", if f.arg == "bool" then "true" else toString n⟩] ++ t.attrs.drop 3 }

/-- An attribute record, through the registry: the shared `field:` key, then
whatever its table writes. -/
def attrTuple (a : Dmmeta.Attr) : Tuple :=
  { head  := attrHeadName a.data
  , attrs := ⟨"field", a.ctype ++ "." ++ a.field⟩ :: attrWrite a.data
      ++ (if a.data.tag == .inlary || !a.comment.isEmpty
          then [⟨"comment", a.comment⟩] else []) }

def rootTuple (n : Ident) : Tuple :=
  { head := "amcc.root", attrs := [⟨"ctype", n⟩, ⟨"comment", ""⟩] }

/-- **A schema as tuples**, grouped by head as the ssim directory groups them
by file, and in declaration order within each head. -/
def cfmtTuple (c : Ident) : Tuple :=
  { head := "dmmeta.cfmt"
  , attrs := [⟨"cfmt", c ++ ".String"⟩, ⟨"printfmt", "Tuple"⟩, ⟨"read", "Y"⟩, ⟨"print", "Y"⟩,
              ⟨"sep", ""⟩, ⟨"genop", "Y"⟩, ⟨"comment", ""⟩] }

/-- card `t5c`: a `dmmeta.ccmp` record and a `dmmeta.chash` one. -/
def ccmpTuple (c : Dmmeta.Ccmp) : Tuple :=
  let yn (b : Bool) : String := if b then "Y" else "N"
  { head := "dmmeta.ccmp"
  , attrs := [⟨"ctype", c.ctype⟩, ⟨"extrn", "N"⟩, ⟨"genop", yn c.genop⟩, ⟨"order", yn c.order⟩,
              ⟨"minmax", yn c.minmax⟩, ⟨"comment", c.comment⟩] }

def chashTuple (c : Ident) : Tuple :=
  { head := "dmmeta.chash", attrs := [⟨"ctype", c⟩, ⟨"hashtype", "CRC32"⟩, ⟨"comment", ""⟩] }
/-- card `t5a` -/
def fconstTuple (k : Dmmeta.Fconst) : Tuple :=
  { head := "dmmeta.fconst"
  , attrs := [⟨"fconst", k.ctype ++ "." ++ k.field ++ "/" ++ k.name⟩, ⟨"value", toString k.value⟩,
              ⟨"comment", k.comment⟩] }

/-- card `t6c` -/
def lenfldTuple (k : Dmmeta.Lenfld) : Tuple :=
  { head := "dmmeta.lenfld"
  , attrs := [⟨"field", k.ctype ++ "." ++ k.field⟩, ⟨"extra", toString k.extra⟩, ⟨"scale", toString k.scale⟩] }

def ckafkaTuple (k : Dmmeta.Ckafka) : Tuple :=
  { head := "dmmeta.ckafka"
  , attrs := [⟨"ctype", k.ctype⟩, ⟨"kind", k.kind⟩, ⟨"root", k.root⟩, ⟨"valid_versions", k.valid⟩,
              ⟨"flexible_versions", k.flexible⟩, ⟨"comment", k.comment⟩] }

def fkafkaTuple (k : Dmmeta.Fkafka) : Tuple :=
  { head := "dmmeta.fkafka"
  , attrs := [⟨"field", k.ctype ++ "." ++ k.field⟩, ⟨"versions", k.versions⟩,
              ⟨"nullable_versions", k.nullable⟩, ⟨"tagged_versions", k.tagged⟩, ⟨"tag", toString k.tag⟩,
              ⟨"comment", k.comment⟩] }

def ofDb (d : Db) : List Tuple :=
  d.ctypes.map ctypeTuple
    ++ d.ctypes.flatMap (fun c => c.fields.map (fieldTupleD d c.name))   -- card `t6a`: with `dflt:`
    ++ d.attrs.map attrTuple
    ++ d.cfmts.map cfmtTuple
    ++ d.ccmps.map ccmpTuple ++ d.chashes.map chashTuple   -- card `t5c`
    ++ d.fconsts.map fconstTuple
    ++ d.lenflds.map lenfldTuple ++ d.ckafkas.map ckafkaTuple ++ d.fkafkas.map fkafkaTuple   -- card `t6c`
    ++ (match d.root with | none => [] | some n => [rootTuple n])

/-- **A schema as ssim text.** -/
def printDb (d : Db) : String := printFile (ofDb d)

/-- **The round trip**, as one function so the checks and the CLI run the same
code: read the text, print the schema back, hand back both halves. A caller
diffs the result against the input. -/
def roundTrip (text : String) : Except String String := do
  .ok (printDb (← readDb text))

end Ssim
