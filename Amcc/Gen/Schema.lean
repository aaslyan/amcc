import Amcc.Gen.Llist
import Amcc.Gen.Rbtree
import Amcc.Gen.Thash
import Amcc.Gen.Ohash
import Amcc.Gen.Seq
import Amcc.Gen.Ptrary
import Amcc.Gen.PtraryHeap
import Amcc.Gen.Lary
import Amcc.Gen.InlaryVar
import Amcc.Gen.BheapRest
import Amcc.Gen.Cascdel
import Amcc.Gen.Bitfld
import Amcc.Gen.Charset
import Amcc.Gen.Bitset
import Amcc.Gen.Sort
import Amcc.Gen.Curs
import Amcc.Gen.T5b
import Amcc.Templates.Layout
import Amcc.Templates.Smallstr
import Amcc.Templates.Varlen
import Amcc.Templates.Fbuf
import Amcc.Templates.Ssim
import Amcc.Gen.Fconst
import Amcc.Gen.Alias
import Amcc.Gen.Delptr
import Amcc.Gen.Init
import Amcc.Gen.Bitcurs
import Amcc.Gen.Msgs
import Amcc.Gen.Kafka
import Amcc.Gen.SsimLoad
import Amcc.Gen.Fcmp
import Amcc.Gen.CcmpS
import Amcc.Gen.Lru
import Amcc.Gen.Winmm
import Amcc.Gen.Wheel
import Amcc.Gen.Rangemap
import Amcc.Gen.Ufind

/-!
# A whole schema into one translation unit

`genSchema` is the generator `amcc --ssim <spec> --out <dir>` runs. It sorts
the ctypes into layout order (`Dmmeta.Db.layoutSorted`), checks the schema,
lowers every record ctype to a struct, and dispatches each field on its
reftype — `Llist`, `Atree`, `Rbtree`, `Thash`, `Bheap`, `Tary`, `Inlary` of a ctype,
`Tpool`; `Val`, `Pkey` and `Upptr` are plain struct fields — collecting the
fields each emitter adds to the owner and to the element. Then come the
cross-references of every element ctype (`<E>_XrefMaybe`, `<E>_Unxref`)
and last the pools, whose `Delete` calls `Unxref`. Callees always precede
callers, as the subset requires.

## Xref

For element ctype `E`, the `dmmeta.xref` records of the indexes over `E`, in
file order, give `bool E_XrefMaybe(E *row)` and `void E_Unxref(E *row)`:

* each index's `inscond` is evaluated on `row`; an index under the root is
  reached directly, any other through its `via` up-pointer on `row`;
* `XrefMaybe` first checks every way the insertion can fail — an index whose
  condition holds but whose parent pointer is `NULL`, a unique hash already
  holding another row with the key — and returns `false` having written
  nothing; only then does it insert into every index whose condition holds.
  `amc` inserts as it goes and leaves earlier insertions in place on a
  failure (`docs/DIVERGENCE.md` §1, the non-atomic `XrefMaybe`); this is the
  all-or-nothing form the round asks for;
* `Unxref` removes `row` from every index it is in and clears every `via`.

The parent is read from the `via` up-pointer, which the caller sets before
`XrefMaybe`: `amc` resolves a `via` path through an index lookup on a key,
and the paths in scope here are single up-pointers.
-/

namespace Amcc.Gen

open CSubset Dmmeta

/-- One indexed field, resolved. -/
structure Indexed where
  ctx : FieldCtx
  /-- The schema's owner and field, for the attribute records. -/
  ownerName : CSubset.Ident
  field : Field
  /-- A `Thash` with `open:Y`: the open-addressing variant (`Amcc/Gen/Ohash.lean`). -/
  openHash : Bool := false
  deriving Repr

/-- The membership flag an index keeps on the element. -/
def memberFlag (ix : Indexed) : CSubset.Ident := ix.ctx.xfN "in"

/-- What `XrefMaybe` calls to insert, and whether it returns a `bool`. -/
def insertOp : Reftype → Option (String × Bool)
  | .Llist => some ("Insert", false)
  | .Atree => some ("Insert", false)
  | .Rbtree => some ("Insert", false)
  | .Bheap => some ("Insert", false)
  | .Thash => some ("InsertMaybe", true)
  -- card `ptrary-rest`: `amc`'s `XrefMaybe` calls a `Ptrary`'s `Insert`
  | .Ptrary => some ("Insert", false)
  -- card `tier3-small`: and a `Ptr`'s `InsertMaybe` (`ctype.cpp`)
  | .Ptr => some ("InsertMaybe", true)
  | _ => none

/-- An `inscond` as an expression on `row`. -/
def condExpr (d : Db) (elemCtype : CSubset.Ident) : Cond → Expr
  | .tt => bl true
  | .ff => bl false
  | .fld f => rf "row" (mangle f)
  | .cmp f ne n =>
    let t := (scalarField d elemCtype f).getD .u64
    (if ne then Amcc.Gen.ne else Amcc.Gen.eq) (rf "row" (mangle f)) (litOf t n)
  | .not c => lnot (condExpr d elemCtype c)
  | .and a b => land (condExpr d elemCtype a) (condExpr d elemCtype b)
  | .or a b => lor (condExpr d elemCtype a) (condExpr d elemCtype b)

/-- One xref, resolved. -/
structure XrefIx where
  ix : Indexed
  cond : Expr
  /-- The `via` up-pointer's C name on the element, if any. -/
  via : Option CSubset.Ident
  /-- The struct the `via` points at. -/
  viaTo : CSubset.Ident := ""
  /-- `some (key, type)` for a unique hash. -/
  uniq : Option CSubset.Ident
  /-- The unique key is a string: `Find` takes its span (card `thash-g-ixspec`). -/
  uniqStr : Bool := false
  deriving Repr

def xk (k : Nat) (s : String) : CSubset.Ident := s!"_{s}{k}"

/-- The row's unique key as `Find`'s argument: the field, or a string key's span. -/
def keyArg (str : Bool) (key : CSubset.Ident) : Expr :=
  if str then Thash.keySpan key "row" else rf "row" key

/-- The parent arguments for index `k`. -/
def parArgs (x : XrefIx) (k : Nat) : List Expr :=
  match x.ix.ctx.glob with
  | some _ => []
  | none => [rv (xk k "p")]

/-- card `t5a`: an index's own check before any insert, if it has one: the
function `XrefMaybe` calls and its arguments after the parent's. A unique
hash finds the row's key (`Find`), a `Ptr` reads its one row (`Get`); `NULL`
or the row itself says the row fits. -/
def XrefIx.fitCall? (x : XrefIx) : Option (String × List Expr) :=
  match x.uniq with
  | some key => some ("Find", [keyArg x.uniqStr key])
  | none => if x.ix.field.reftype == .Ptr then some ("Get", []) else none

def xrefMaybeDef (elem : CSubset.Ident) (xs : List XrefIx) : FunDef :=
  let ks := xs.zipIdx
  { name := s!"{elem}_XrefMaybe", params := [("row", ptrT elem)], ret := some (.scalar .bool)
  , locals := ks.flatMap (fun (x, k) =>
      [boolL (xk k "c")] ++ (if x.ix.ctx.glob.isNone then [ptrL (xk k "p") x.ix.ctx.owner] else [])
      ++ (if x.fitCall?.isSome then [ptrL (xk k "f") elem] else [])) ++ [boolL "_ok"] ++ (if xs.any (fun x => x.ix.field.reftype == .Thash || x.ix.field.reftype == .Ptr) then [boolL "_t"] else [])
  , body := blk <|
      [set (lv "_ok") (bl true)] ++
      ks.map (fun (x, k) => set (lv (xk k "c")) x.cond)
      ++ ks.flatMap (fun (x, k) => match x.ix.ctx.glob, x.via with
          | none, some v =>
            [ set (lv (xk k "p")) (rf "row" v)
            , when (land (rv (xk k "c")) (isNull (xk k "p") x.ix.ctx.owner)) [ret (bl false)] ]
          | _, _ => [])
      ++ ks.flatMap (fun (x, k) => match x.fitCall? with
          | some (op, args) =>
            [ when (rv (xk k "c"))
              [ callTo (xk k "f") (x.ix.ctx.fn op) (parArgs x k ++ args)
              , when (land (notNull (xk k "f") elem) (ne (rv (xk k "f")) (rv "row"))) [ret (bl false)] ] ]
          | none => [])
      ++ ks.flatMap (fun (x, k) => match insertOp x.ix.field.reftype with
          | some (op, true) => [when (rv (xk k "c"))
              [callTo "_t" (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"]), set (lv "_ok") (land (rv "_ok") (rv "_t"))]]
          | some (op, false) => [when (rv (xk k "c")) [call (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"])]]
          | none => [])
      ++ [ret (rv "_ok")] }

def unxrefDef (elem : CSubset.Ident) (xs : List XrefIx) : FunDef :=
  let ks := xs.zipIdx.reverse
  let vias := (xs.filterMap (fun x => x.via.map (fun v => (v, x.viaTo)))).eraseDups
  { name := s!"{elem}_Unxref", params := [("row", ptrT elem)], ret := none
  , locals := ks.flatMap (fun (x, k) => if x.ix.ctx.glob.isNone then [ptrL (xk k "p") x.ix.ctx.owner] else [])
  , body := blk <|
      ks.flatMap (fun (x, k) =>
        let rm := call (x.ix.ctx.fn "Remove") (parArgs x k ++ [rv "row"])
        match x.ix.ctx.glob, x.via with
        | some _, _ => [when (rf "row" (memberFlag x.ix)) [rm]]
        | none, some v =>
          [ set (lv (xk k "p")) (rf "row" v)
          , when (land (rf "row" (memberFlag x.ix)) (notNull (xk k "p") x.ix.ctx.owner)) [rm] ]
        | none, none => [])
      ++ vias.map (fun (v, t) => set (fx "row" v) (nul t)) }

/-- The C name of the global holding the root. -/
def rootGlobal (r : CSubset.Ident) : CSubset.Ident := "g_" ++ mangle r

/-- The reftypes generated this round. -/
def generated : Reftype → Bool
  | .Val | .Pkey | .Upptr | .Ptr | .Llist | .Atree | .Rbtree | .Thash | .Bheap | .Tary | .Inlary | .Tpool
  | .Smallstr => true
  | .Ptrary => true   -- card `ptrary`
  -- card `varlen`
  | .Varlen => true
  -- card `fbuf`
  | .Fbuf => true
  | .Lary => true   -- card `lary`
  | .Bitfld => true   -- card `tier3-small`
  | .Charset => true   -- card `tier4`
  | .Alias => true   -- card `t6a`
  | .Delptr => true   -- card `t6a`
  | .Opt => true   -- card `t6c`
  | .Ufind => true   -- card `ufind`
  | _ => false

/-- Every indexed or pooled field, resolved. -/
def indexedFields (d : Db) : List Indexed :=
  d.ctypes.flatMap (fun o => o.fields.filterMap (fun f =>
    -- card `tier5-triage`: a `Val` that is a bit set has functions
    if (f.reftype == .Val && !d.bitsetQ o.name f.name) || f.reftype == .Pkey || f.reftype == .Upptr then none
    else some
      { ctx := { owner := mangle o.name, elem := mangle f.arg, fld := mangle f.name
               , glob := if d.root == some o.name then some (rootGlobal o.name) else none
               , xf := if d.root == some o.name then mangle f.name
                       else s!"{FieldCtx.lower (mangle o.name)}_{mangle f.name}" }
      , ownerName := o.name, field := f
      , openHash := f.reftype == .Thash && d.thashOpen o.name f.name }))

/-- card `bheap-rest`: a `Bheap`'s `inscond` on `row` (`true` without an xref). -/
def bheapCond (d : Db) (ix : Indexed) : Expr :=
  match d.attr? .xref ix.ownerName ix.field.name with
  | some (.xref ic _) => match Cond.parse ic with
    | .ok c => condExpr d ix.field.arg c
    | .error _ => bl true
  | _ => bl true

/-- card `tier3-small`: a `Bitfld` resolved (`Gen/Bitfld.lean`); the checker
has placed the run inside an integer source field. -/
def bitfldOf (d : Db) (ix : Indexed) : Option Bitfld.Bf := do
  let (off, w, x) ← d.bitfld? ix.ownerName ix.field.name
  let st ← scalarField d ix.ownerName x
  let ft ← (d.find? ix.field.arg).bind Ctype.scalar
  pure { c := ix.ctx, src := mangle x, st, ft, off, w }

/-- card `tier4`: a `Charset`'s expression, `charrange`, and the runs it names
(the checker has read them). -/
def charsetOf (d : Db) (ix : Indexed) : Option (String × Bool × List (Nat × Nat)) :=
  match d.attr? .charset ix.ownerName ix.field.name with
  | some (.charset e r _) => (charsetRuns e.toList r).map (e, r, ·)
  | _ => none
/-- card `tier5-triage`: `amc`'s `$Present` for a mask: `Present` for one
named `pmask`, otherwise its name in camel case (`strptr_PrintCamel`). -/
def pmaskName (f : CSubset.Ident) : String :=
  if f == "pmask" then "Present"
  else String.join ((f.splitOn "_").map String.capitalize)

/-- card `tier5-triage`: a bit set resolved (`Gen/Bitset.lean`), with its
members when it is a presence mask; the checker has made the word an
integer field. -/
def bitsetOf (d : Db) (ix : Indexed) : Option (Bitset.Bs × List Pmask.Pm) := do
  let t ← scalarField d ix.ownerName ix.field.name
  let b : Bitset.Bs := { c := ix.ctx, t }
  let ms : List Pmask.Pm := if d.pmaskQ ix.ownerName ix.field.name then
      (d.pmaskMembers ix.ownerName).zipIdx.map (fun (m, k) =>
        { b, m := mangle m, bit := k, nm := pmaskName ix.field.name })
    else []
  pure (b, ms)

/-- card `t5c`: a `Ptrary`'s sort (`Gen/Sort.lean`), when it has a
`dmmeta.fsort`; the checker has made the sort field a scalar of the element. -/
def sortOf (d : Db) (ix : Indexed) : Option Sort.St :=
  match d.attr? .fsort ix.ownerName ix.field.name with
  | some (.fsort ty c x) =>
    (scalarField d c x).map fun kt => { c := ix.ctx, key := mangle x, kt, sorttype := ty }
  | _ => none

/-- card `t5c`: a `ccmp` ctype resolved (`Gen/Ccmp.lean`): every field a
scalar `Val` (not an `i64`, which would compare unsigned). -/
def ccmpOf (d : Db) (r : Dmmeta.Ccmp) : Except String Ccmp.Cc := do
  let c ← match d.find? r.ctype with
    | some c => pure c
    | none => throw s!"dmmeta.ccmp: ctype {r.ctype} is not declared"
  let fs ← c.fields.mapM fun f => do
    if f.reftype != .Val || f.arg == "i64" then
      throw s!"dmmeta.ccmp {r.ctype}: field {f.name} is not a u8, u32, u64 or bool Val (not generated this round)"
    match (d.find? f.arg).bind Ctype.scalar with
    | some t => pure (mangle f.name, t)
    | none => throw s!"dmmeta.ccmp {r.ctype}: field {f.name} is not a u8, u32, u64 or bool Val (not generated this round)"
  pure { name := mangle r.ctype, fs, order := r.order, minmax := r.minmax, hash := d.chashes.contains r.ctype }

/-- card `t6b`: a `ccmp` ctype with a string field (`Gen/CcmpS.lean`). -/
def ccmpHasStr (d : Db) (cn : Dmmeta.Ident) : Bool := (d.find? cn).any (fun c => c.fields.any (·.reftype == .Smallstr))

/-- card `t5c`: every `ccmp` ctype; a `chash` needs a `ccmp`. -/
def ccmps (d : Db) : Except String (List Ccmp.Cc) := do
  for h in d.chashes do
    if !d.ccmps.any (·.ctype == h) then throw s!"dmmeta.chash {h}: generated only with a dmmeta.ccmp"
  (d.ccmps.filter (fun r => !ccmpHasStr d r.ctype)).mapM (ccmpOf d)   -- card `t6b`: string ctypes apart

/-! ### card `t6a`: `Alias` -/

/-- An alias resolved (`Gen/Alias.lean`); the checker has made the source a
scalar `Val` of the same ctype and type. -/
def aliasOf (d : Db) (ix : Indexed) : Option Alias.Al := do
  let (_, x) ← match d.attr? .falias ix.ownerName ix.field.name with
    | some (.falias c x) => some (c, x)
    | _ => none
  let t ← scalarField d ix.ownerName x
  pure { c := ix.ctx, src := mangle x, t }

/-- Whether an alias has a reader: its owner is read from an ssim line and
its source is one of the line's fields. -/
def aliasReads (d : Db) (ix : Indexed) : Bool :=
  d.cfmts.contains ix.ownerName &&
    match d.attr? .falias ix.ownerName ix.field.name, d.find? ix.ownerName with
    | some (.falias _ x), some c =>
      match c.fields.find? (·.name == x) with
      | some f => match Templates.Ssim.kindOf d ix.ownerName f with
        | some (some _) => true
        | _ => false
      | none => false
    | _, _ => false

/-- card `t6a`: a `Delptr` resolved (`Gen/Delptr.lean`): the value's type, a
scalar or a record. -/
def delptrOf (d : Db) (ix : Indexed) : Option Delptr.Dp := do
  let c ← d.find? ix.field.arg
  pure { c := ix.ctx, t := match c.scalar with
                            | some t => .scalar t
                            | none => .strct (mangle c.name) }

/-- card `t6a`: every ctype with a non-zero default, and its `Init`
(`Gen/Init.lean`): the scalar `Val` fields with one, in declaration order. -/
def inits (d : Db) : List Init.In :=
  d.ctypes.filterMap fun c =>
    let fs := c.fields.filterMap fun f =>
      match d.dflts.find? (fun (o, x, _) => o == c.name && x == f.name) with
      | some (_, _, n) =>
        if f.reftype == .Val then ((d.find? f.arg).bind Ctype.scalar).map fun t => (mangle f.name, t, n) else none
      | none => none
    if fs.isEmpty || c.scalar.isSome then none
    else some { c := { owner := mangle c.name, elem := mangle c.name, fld := "", xf := ""
                     , glob := if d.root == some c.name then some (rootGlobal c.name) else none }, fs }

/-- Every alias reader, emitted after the readers they call. -/
def aliasReaders (d : Db) (ixs : List Indexed) : List FunDef :=
  ixs.filterMap fun ix =>
    if ix.field.reftype == .Alias && aliasReads d ix then (aliasOf d ix).map Alias.readDef else none

/-- One field's emission, given the final structs (only `Tary` needs them). -/
def emitField (d : Db) (structs : List StructDef) (unxrefOf : CSubset.Ident → Option CSubset.Ident) (ix : Indexed) :
    Except String Emit :=
  let c := ix.ctx
  let keyOf (tag : AttrTag) : Except String (CSubset.Ident × ScalarTy) :=
    match d.attr? tag ix.ownerName ix.field.name with
    | some (.sortfld ct x) | some (.thash ct x _ _) =>
      match scalarField d ct x with
      | some t => .ok (mangle x, t)
      | none => .error s!"{ix.ownerName}.{ix.field.name}: key {ct}.{x} is not a scalar field"
    | _ => .error s!"{ix.ownerName}.{ix.field.name}: missing dmmeta.{tag.name}"
  match ix.field.reftype with
  | .Llist => .ok (Llist.emit c)
  | .Ufind => .ok (Ufind.emit c)
  -- card `tier4`: an `Atree` is generated as an `Rbtree` (`atreeAsRbtree` does it first)
  | .Atree => do let (k, t) ← keyOf .sortfld; .ok (Rbtree.emit c k t)
  | .Rbtree => do let (k, t) ← keyOf .sortfld; .ok (Rbtree.emit c k t)
  -- card `bheap-rest`: the rest of `amc`'s functions; `Set` reads the `inscond`
  | .Bheap => do let (k, t) ← keyOf .sortfld; .ok (Bheap.emitAll c k t (bheapCond d ix))
  | .Thash =>
    -- card `thash-strkey`: a key that is an `rpascal` `Smallstr` field
    -- card `thash-nonunique`: `unique:N` (chained only) has no duplicate search
    let u := d.thashUnique ix.ownerName ix.field.name
    match thashStrKey? d ix.ownerName ix.field.name with
    | some (x, _) => .ok (Thash.emitStr c (mangle x) u)
    | none => do
      let (k, t) ← keyOf .thash
      if ix.openHash then .ok (Ohash.emit c k t) else .ok (Thash.emit c k t u)
  | .Tary => .ok (Tary.emit c structs)
  -- card `ptrary`: an array of row pointers; `unique:N` keeps no flag
  | .Ptrary =>
    -- card `ptrary-rest`: heap-like (`Gen/PtraryHeap.lean`)
    if d.ptraryHeap ix.ownerName ix.field.name then .ok (PtraryHeap.emit c)
    else
      let e := Ptrary.emit c (d.ptraryUnique ix.ownerName ix.field.name)
      -- card `t5c`: its sort functions
      match sortOf d ix with
      | some s => .ok { e with funs := e.funs ++ Sort.funs s }
      | none => .ok e
  -- card `tier3-small`: under an xref, `InsertMaybe` and `Remove` too
  | .Ptr => .ok (if (d.attr? .xref ix.ownerName ix.field.name).isSome then Ptr.emitX c else Ptr.emit c)
  -- card `tier3-small`
  | .Bitfld => match bitfldOf d ix with
    | some b => .ok (Bitfld.emit b)
    | none => .error s!"{ix.ownerName}.{ix.field.name}: Bitfld without a usable dmmeta.bitfld"
  -- card `tier4`
  | .Charset => match charsetOf d ix with
    | some (_, _, rs) => .ok (Charset.emit c rs)
    | none => .error s!"{ix.ownerName}.{ix.field.name}: Charset without a usable dmmeta.charset"
  -- card `t6a`
  | .Alias => match aliasOf d ix with
    | some a => .ok (Alias.emit a)
    | none => .error s!"{ix.ownerName}.{ix.field.name}: Alias without a usable dmmeta.falias"
  | .Delptr => match delptrOf d ix with
    | some q => .ok (Delptr.emit q)
    | none => .error s!"{ix.ownerName}.{ix.field.name}: Delptr of an unknown ctype"
  -- card `tier5-triage`: a `Val` here is a bit set (`indexedFields`)
  | .Val => match bitsetOf d ix with
    -- card `t6a`: and its `bitcurs`
    | some (b, ms) => let e := Bitset.emit b ms
      .ok { e with structs := e.structs ++ [Bitcurs.struct b], funs := e.funs ++ Bitcurs.funs b }
    | none => .error s!"{ix.ownerName}.{ix.field.name}: a bit set's word must be an integer field"
  | .Tpool => .ok (Tpool.emit c structs (unxrefOf c.elem))
  -- card `lary`: a pool too; its `RemoveLast` calls `Unxref`
  | .Lary => .ok (Lary.emit c structs (unxrefOf c.elem))
  | .Inlary =>
    match (d.find? ix.field.arg).bind Ctype.scalar, d.inlaryMax? ix.ownerName ix.field.name with
    | none, some n =>
      -- card `inlary-rest`: `Max`; `min < max` is the counted form
      match Inlary.counted? d ix.ownerName ix.field.name with
      | none => .ok (Inlary.emitF c n)
      | some 0 => .ok (Inlary.emitV c structs n (unxrefOf c.elem))
      | some _ => .error s!"{ix.ownerName}.{ix.field.name}: Inlary with 0 < min < max is not generated this round"
    | some _, _ => .ok {}   -- an inline array of scalars: a plain struct field
    | none, none => .error s!"{ix.ownerName}.{ix.field.name}: Inlary without a bound"
  | .Smallstr =>
    -- `rpascal`: the count byte and four operations (`Templates/Smallstr.lean`).
    -- Padded shapes lower to their array and get no operations: their
    -- read-back law needs a side condition `amc` never states
    -- (`docs/DIVERGENCE.md` §3.7).
    match d.withBuiltins.smallstr? ix.ownerName ix.field.name with
    | some (n, .rpascal, _, _) =>
      let nm := Templates.Smallstr.names c.owner c.fld
      .ok { ownerFields := Templates.Smallstr.ownerFields nm
            funs := Templates.Smallstr.defsFor nm c.owner c.fld n }
    | some _ => .ok {}
    | none => .error s!"{ix.ownerName}.{ix.field.name}: Smallstr without dmmeta.smallstr"
  | .Varlen =>
    -- card `varlen`: the tail inline, its array and count on the owner
    -- (`Templates/Varlen.lean`)
    match Templates.Varlen.reject? d ix.ownerName ix.field with
    | some e => .error e
    | none =>
      let n := Templates.Varlen.capOf d ix.ownerName ix.field.name
      let nm := Templates.Varlen.names c.owner c.fld
      .ok { ownerFields := Templates.Varlen.ownerFields nm c.fld n
            funs := Templates.Varlen.defsFor nm c.owner c.fld n }
  | .Fbuf => do
    -- card `fbuf`: the buffer inline, its state on the owner (`Templates/Fbuf.lean`)
    let (k, n, input) ← Templates.Fbuf.resolve d ix.ownerName ix.field
    let nm := Templates.Fbuf.names c.owner c.fld
    .ok { ownerFields := Templates.Fbuf.ownerFields nm n
          funs := Templates.Fbuf.defsFor nm c.owner k n input }
  -- card `t6c`: the record inline on the owner; its functions are the message's (`Gen/Msgs.lean`)
  | .Opt => .ok { ownerFields := Msgs.ownerField d ix.field }
  | r => .error s!"{ix.ownerName}.{ix.field.name}: reftype {r.name} is not generated this round"

/-- The xrefs over each element ctype, in file order of their records. -/
def xrefsByElem (d : Db) (ixs : List Indexed) : Except String (List (CSubset.Ident × List XrefIx)) := do
  let mut out : List (CSubset.Ident × List XrefIx) := []
  for a in d.attrs do
    match a.data with
    | .xref ic via =>
      match ixs.find? (fun ix => ix.ownerName == a.ctype && ix.field.name == a.field) with
      | none => throw s!"xref {a.ctype}.{a.field}: no such index"
      | some ix =>
        let c ← match Cond.parse ic with
          | .ok c => pure c
          | .error e => throw s!"xref {a.ctype}.{a.field}: inscond: {e}"
        let viaC := if via.isEmpty then none else (splitQual? via).map (fun p => mangle p.2)
        let uniq := match d.attr? .thash ix.ownerName ix.field.name with
          | some (.thash _ x true _) => some (mangle x)
          | _ => none
        let viaTo := match (if via.isEmpty then none else splitQual? via) with
          | some (vc, vf) => ((d.field? vc vf).map (fun u => mangle u.arg)).getD ""
          | none => ""
        let uniqStr := uniq.isSome && (thashStrKey? d ix.ownerName ix.field.name).isSome
        let x : XrefIx := { ix, cond := condExpr d ix.field.arg c, via := viaC, viaTo, uniq, uniqStr }
        let e := ix.ctx.elem
        -- an index under a non-root owner with no `via` has no way to its
        -- parent: the client maintains it by direct calls, and `XrefMaybe` and
        -- `Unxref` leave it alone (`docs/DIVERGENCE.md` §4.8)
        if ix.ctx.glob.isNone && viaC.isNone then continue
        out := match out.find? (fun p => p.1 == e) with
          | some _ => out.map (fun p => if p.1 == e then (p.1, p.2 ++ [x]) else p)
          | none => out ++ [(e, [x])]
    | _ => pure ()
  return out

/-! ### card `cascdel` -/

/-- The indexes with a `dmmeta.cascdel` record, each with the `Delete` its
`Cascdel` calls: that of the element's root `Tpool` (`Dmmeta.cascdelPool?`). -/
def cascdels (d : Db) (ixs : List Indexed) : List (Indexed × CSubset.Ident) :=
  ixs.filterMap fun ix =>
    if !d.cascdelQ ix.ownerName ix.field.name then none else
    (d.cascdelPool? ix.field.arg).bind fun pf =>
      (ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)).map
        fun j => (ix, j.ctx.fn "Delete")

/-- An index's `Cascdel`, by its reftype. -/
def cascdelDef (ix : Indexed) (del : CSubset.Ident) : Option FunDef :=
  match ix.field.reftype with
  | .Llist => some (Cascdel.llistDef ix.ctx del)
  | .Ptrary => some (Cascdel.ptraryDef ix.ctx del)
  | .Thash => if ix.openHash then none else some (Cascdel.thashDef ix.ctx del)
  | .Ptr => some (Cascdel.ptrDef ix.ctx del)   -- card `tier3-small`
  | .Rbtree => some (Cascdel.llistDef ix.ctx del)   -- card `tier4`: `First` and `n`, as a list's
  | .Bheap => some (Cascdel.bheapDef ix.ctx del)   -- card `tier3-last`
  | _ => none

/-- `Thash.GetOrCreate`'s arguments for an index (card `cascdel`), when `amc`
would emit it and the subset can: a chained root `Thash` with a scalar key,
an xref over it, and a root `Tpool` of its element without a `Varlen` tail
— the pool's `Delete` and
`Alloc`, the element's `XrefMaybe`, the key and its type. -/
def getOrCreateOf (d : Db) (ixs : List Indexed) (ix : Indexed) :
    Option (CSubset.Ident × CSubset.Ident × CSubset.Ident × CSubset.Ident × ScalarTy) :=
  if ix.field.reftype != .Thash || ix.openHash || ix.ctx.glob.isNone || !d.xrefReaches ix.ownerName ix.field.name
    || (thashStrKey? d ix.ownerName ix.field.name).isSome
    -- `amc`'s `CanGetOrCreateQ`: no `Varlen` tail on the element
    || (d.find? ix.field.arg).any (fun e => e.fields.any (·.reftype == .Varlen)) then none else
  match d.attr? .thash ix.ownerName ix.field.name with
  | some (.thash ct x _ _) =>
    match scalarField d ct x, d.cascdelPool? ix.field.arg with
    | some kt, some pf =>
      (ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)).map fun j =>
        (j.ctx.fn "Delete", j.ctx.fn "Alloc", s!"{ix.ctx.elem}_XrefMaybe", mangle x, kt)
    | _, _ => none
  | _ => none

/-- Every `GetOrCreate` (card `cascdel`). -/
def getOrCreates (d : Db) (ixs : List Indexed) : List FunDef :=
  ixs.filterMap fun ix => (getOrCreateOf d ixs ix).map fun (del, al, xm, k, kt) =>
    Cascdel.getOrCreateDef ix.ctx del al xm k kt

/-! ### cards `lru`, `winmm`, `wheel` -/

/-- Resolved `amcc.lru` records, paired with their target `Llist` index. -/
def lrusOf (d : Db) (ixs : List Indexed) : List (Indexed × Lru.Cfg) :=
  d.attrs.filterMap fun a =>
    match a.data with
    | .lru ageOpt maxOpt =>
      (ixs.find? (fun ix => ix.ownerName == a.ctype && ix.field.name == a.field && ix.field.reftype == .Llist)).map fun ix =>
        let del := (d.cascdelPool? ix.field.arg).bind fun pf =>
          (ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)).map
            fun j => j.ctx.fn "Delete"
        (ix, { c := ix.ctx
             , agefld := ageOpt.map (fun (_, f) => mangle f)
             , maxfld := maxOpt.map (fun (_, f) => mangle f)
             , del })
    | _ => none

/-- Resolved `amcc.winmm` records, paired with their window `Llist` and monotonic `Llist` indexes. -/
def winmmsOf (d : Db) (ixs : List Indexed) : List (Indexed × Indexed × Winmm.Cfg) :=
  d.attrs.filterMap fun a =>
    match a.data with
    | .winmm (mc, mf) (vc, vf) isMax => do
      let ix ← ixs.find? (fun i => i.ownerName == a.ctype && i.field.name == a.field && i.field.reftype == .Llist)
      let mix ← ixs.find? (fun i => i.ownerName == mc && i.field.name == mf && i.field.reftype == .Llist)
      let vt ← scalarField d vc vf
      pure (ix, mix, { c := ix.ctx, mc := mix.ctx, valfld := mangle vf, vt, isMax })
    | _ => none

/-- Resolved Stage-A `amcc.wheel` records, paired with their `Inlary` and slot-`Llist` indexes. -/
def wheelsOf (d : Db) (ixs : List Indexed) : List (Indexed × Indexed × Wheel.Cfg) :=
  d.attrs.filterMap fun a =>
    match a.data with
    | .wheel (lc, lf) (_, df) (_, nf) (_, cf) => do
      let ix ← ixs.find? (fun i => i.ownerName == a.ctype && i.field.name == a.field && i.field.reftype == .Inlary)
      let lix ← ixs.find? (fun i => i.ownerName == lc && i.field.name == lf && i.field.reftype == .Llist)
      let slots ← d.inlaryMax? a.ctype a.field
      pure (ix, lix, { c := ix.ctx, lc := lix.ctx, slots
                     , duefld := mangle df, nowfld := mangle nf, cntfld := mangle cf })
    | _ => none

/-- Resolved `amcc.rangemap` records, paired with their `Rbtree` index. -/
def rangemapsOf (d : Db) (ixs : List Indexed) : List (Indexed × Rangemap.Cfg) :=
  d.attrs.filterMap fun a =>
    match a.data with
    | .rangemap (lc, lf) (_, hf) => do
      let ix ← ixs.find? (fun i => i.ownerName == a.ctype && i.field.name == a.field && i.field.reftype == .Rbtree)
      let vt ← scalarField d lc lf
      let del :=
        if d.xrefReaches a.ctype a.field then
          (d.cascdelPool? ix.field.arg).bind fun pf =>
            (ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)).map
              fun j => j.ctx.fn "Delete"
        else none
      pure (ix, { c := ix.ctx, lofld := mangle lf, hifld := mangle hf, vt, del })
    | _ => none

/-! ### card `cursors` -/

/-- A field's cursors (card `cursors`), by its reftype: every list, chained
hash, array and heap gets them. `none`: the field has none (an open hash,
an inline array of scalars, a value). -/
def cursEmit (d : Db) (ix : Indexed) : Option Curs.CEmit :=
  let c := ix.ctx
  match ix.field.reftype with
  | .Llist => some (Curs.llistEmit c)
  | .Rbtree => some (Curs.rbtreeEmit c)   -- card `tier4`
  | .Thash => if ix.openHash then none else some (Curs.thashEmit c)
  | .Ptrary | .Lary | .Tary => some (Curs.arrEmit c c.args)
  | .Inlary =>
    match (d.find? ix.field.arg).bind Ctype.scalar, d.inlaryMax? ix.ownerName ix.field.name with
    | none, some _ =>
      -- a fixed `Inlary`'s `N` takes no parent
      if (Inlary.counted? d ix.ownerName ix.field.name).isSome then some (Curs.arrEmit c c.args)
      else some (Curs.arrEmit c [])
    | _, _ => none
  | .Bheap => some (Curs.bheapEmit c)
  | _ => none

/-! ### card `tier4` -/

/-- **An `Atree` field is generated as an `Rbtree`** (`docs/DIVERGENCE.md`
§4.26): the same API (`Insert`, `Remove`, `First`, `Last`, `Next`, `Prev`,
`FirstGe`, `LastLt`, `RemoveFirst`, `RemoveAll`, `InTreeQ`, `EmptyQ`, `curs`,
`Cascdel`), proved; `amc`'s AVL balancing is internal to it. Every pass sees
the field as an `Rbtree`: the generator, the statements, the fuzzer. -/
def atreeAsRbtree (d : Db) : Db :=
  { d with ctypes := d.ctypes.map fun c =>
      { c with fields := c.fields.map fun f =>
          if f.reftype == .Atree then { f with reftype := .Rbtree } else f } }

/-! ### card `t5a`: `Fconst` -/

/-- The fields with `dmmeta.fconst` records, each with its constants in file
order. -/
def fconstFields (d : Db) : List Fconst.Fc :=
  let keys := (d.fconsts.map (fun k => (k.ctype, k.field))).eraseDups
  keys.filterMap fun (c, f) => do
    let t ← scalarField d c f
    some { owner := mangle c, fld := mangle f, ty := t
         , cs := (fconstsOf d c f).map (fun k => (k.name.toUTF8.toList, k.value)) }

/-! ### card `t6b`: a ssim line into a new row (`ssim-load`) -/

/-- The tables a line can go into: each `cfmt` ctype with a root `Tpool`,
its pool's `Alloc`/`Delete`, and its `XrefMaybe` when it has
cross-references. In a schema with a `cfmt`, also every ctype with a root
`Tpool` whose fields are all scalar `Val`s, for `InsertMaybe`. -/
def loadsOf (d : Db) (ixs : List Indexed) (xelems : List CSubset.Ident) : List SsimLoad.Ld :=
  if d.cfmts.isEmpty then [] else
  d.ctypes.filterMap fun c => do
    let cn := c.name
    let pf ← d.cascdelPool? cn
    let j ← ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)
    let e := mangle cn
    let cp : Option (List (CSubset.Ident × ScalarTy)) :=
      c.fields.mapM fun f => (scalarField d cn f.name).map (mangle f.name, ·)
    let ssim := d.cfmts.contains cn
    if !ssim && cp.isNone then none else
    some { elem := e, tag := cn.toUTF8.toList, al := j.ctx.fn "Alloc", del := j.ctx.fn "Delete"
         , xm := if xelems.contains e then some s!"{e}_XrefMaybe" else none, cp, ssim }

/-! ### card `t6b`: a string field's comparison (`fcmp`) -/

/-- The fields with a `dmmeta.fcmp` record. -/
def fcmpFields (d : Db) : List Fcmp.Fc :=
  d.attrs.filterMap fun a => match a.data with
    | .fcmp _ cs => some { owner := mangle a.ctype, fld := mangle a.field, ci := !cs }
    | _ => none

/-- `span_cmp` (when a field or a `ccmp` ctype compares strings), then each
field's `Cmp` and `Lt`. -/
def fcmpFuns (fs : List Fcmp.Fc) (need : Bool := false) : List FunDef :=
  if fs.isEmpty && !need then [] else Fcmp.cmpDef :: fs.flatMap Fcmp.defs

/-- A `ccmp` ctype with string fields resolved: an `rpascal` `Smallstr`
compares as a string (folding case under `fcmp casesens:N`), any other field
as `ccmpOf`'s scalar; no `chash`. -/
def ccmpSOf (d : Db) (r : Dmmeta.Ccmp) : Except String CcmpS.Cs := do
  let c ← match d.find? r.ctype with
    | some c => pure c
    | none => throw s!"dmmeta.ccmp: ctype {r.ctype} is not declared"
  if d.chashes.contains r.ctype then
    throw s!"dmmeta.chash {r.ctype}: the hash of a string field is not generated"
  let fs ← c.fields.mapM fun f => do
    if f.reftype == .Smallstr then
      match d.smallstr? r.ctype f.name with
      | some (_, .rpascal, _, _) =>
        let ci := match d.attr? .fcmp r.ctype f.name with
          | some (.fcmp _ cs) => !cs
          | _ => false
        pure (mangle f.name, CcmpS.FK.str ci)
      | _ => throw s!"dmmeta.ccmp {r.ctype}: field {f.name} is not an rpascal Smallstr"
    else if f.reftype != .Val || f.arg == "i64" then
      throw s!"dmmeta.ccmp {r.ctype}: field {f.name} is not a u8, u32, u64 or bool Val or a Smallstr (not generated this round)"
    else match (d.find? f.arg).bind Ctype.scalar with
      | some t => pure (mangle f.name, CcmpS.FK.val t)
      | none => throw s!"dmmeta.ccmp {r.ctype}: field {f.name} is not a u8, u32, u64 or bool Val (not generated this round)"
  pure { name := mangle r.ctype, fs, order := r.order, minmax := r.minmax }

/-- The `ccmp` ctypes with string fields. -/
def ccmpSs (d : Db) : Except String (List CcmpS.Cs) :=
  (d.ccmps.filter (fun r => ccmpHasStr d r.ctype)).mapM (ccmpSOf d)

/-! ### Row struct packing and key/link co-location -/

/-- Round `off` up to a multiple of `al` (`al = 0` or `1` leaves `off` unchanged). -/
private def alignUp (off al : Nat) : Nat :=
  if al ≤ 1 then off else ((off + al - 1) / al) * al

/-- C17 ABI `(size, align)` on LP64 targets for a lowered `CSubset.Ty`, using
already-computed sizes for earlier structs in topological order. -/
private def tySizeAlign (env : List (CSubset.Ident × Nat × Nat)) : CSubset.Ty → Nat × Nat
  | .scalar .bool | .scalar .u8 => (1, 1)
  | .scalar .u32 => (4, 4)
  | .scalar .u64 | .ptr _ => (8, 8)
  | .span => (16, 8)
  | .arr t n =>
    let (s, a) := tySizeAlign env t
    (s * n, a)
  | .strct nm => (env.find? (·.1 == nm)).map (·.2) |>.getD (8, 8)

private def structSizeAlign (env : List (CSubset.Ident × Nat × Nat))
    (fs : List (CSubset.Ident × CSubset.Ty)) : Nat × Nat :=
  let (off, ma) := fs.foldl (fun (off, ma) (_, t) =>
    let (s, a) := tySizeAlign env t
    (alignUp off a + s, max ma a)) (0, 1)
  (alignUp off ma, ma)

/-- Stable descending-alignment partition (`≥ 8`, then `4`, then `< 4`). -/
private def sortByAlignDesc (env : List (CSubset.Ident × Nat × Nat))
    (fs : List (CSubset.Ident × CSubset.Ty)) : List (CSubset.Ident × CSubset.Ty) :=
  let al (f : CSubset.Ident × CSubset.Ty) := (tySizeAlign env f.2).2
  fs.filter (fun f => al f ≥ 8) ++
  fs.filter (fun f => al f == 4) ++
  fs.filter (fun f => al f ≠ 4 && al f < 8)

/-- Ctypes whose exact struct layout must not be altered:
1. the root ctype (`full.root`),
2. ssim records (`dmmeta.cfmt`),
3. length-framed messages (`dmmeta.lenfld`, ctypes with an `Opt` field, or `Opt` target ctypes),
4. Kafka wire codecs (`dmmeta.ckafka`, `dmmeta.fkafka`),
5. ctypes carrying byte-oriented fields (`Varlen`, `Fbuf`, `Smallstr`, `Opt`),
6. transitively, any ctype embedded by value (`Val`, `Base`, `Inlary`) inside any of the above. -/
def pinnedCtypes (full : Db) : List Dmmeta.Ident :=
  let direct : List Dmmeta.Ident :=
    full.ctypes.filterMap fun c =>
      let isPin :=
        full.root == some c.name ||
        full.cfmts.contains c.name ||
        full.lenflds.any (·.ctype == c.name) ||
        full.ckafkas.any (·.ctype == c.name) ||
        full.fkafkas.any (·.ctype == c.name) ||
        c.fields.any (fun f =>
          f.reftype == .Varlen || f.reftype == .Fbuf || f.reftype == .Smallstr || f.reftype == .Opt) ||
        full.ctypes.any (fun c' => c'.fields.any (fun f => f.reftype == .Opt && f.arg == c.name))
      if isPin then some c.name else none
  -- `full.ctypes` is topologically sorted (embedded ctypes precede enclosing ones),
  -- so a single reverse pass propagates pinning to all transitively embedded ctypes.
  full.ctypes.reverse.foldl (fun acc c =>
    if acc.contains c.name then
      let sub := c.fields.filterMap fun f =>
        if f.reftype == .Val || f.reftype == .Base || f.reftype == .Inlary || f.reftype == .Varlen then some f.arg else none
      acc ++ sub.filter (fun a => !acc.contains a)
    else acc) direct

/-- Pairs `(anchorFieldCName, generatedHotFieldCName)` for indexes targeting `elemName`.
Keyed indexes anchor their hot search/link fields to their key field; `Llist` indexes
with a `dmmeta.xref` anchor `next`/`prev` to their `via` up-pointer or single-field
condition so the links stay in the same cache line as their guard and membership flag. -/
private def hotFieldsByKey (full : Db) (ixs : List Indexed) (elemName : CSubset.Ident) :
    List (CSubset.Ident × CSubset.Ident) :=
  ixs.flatMap fun ix =>
    if ix.ctx.elem != elemName then []
    else match ix.field.reftype with
      | .Rbtree =>
        match full.attr? .sortfld ix.ownerName ix.field.name with
        | some (.sortfld _ k) => [(mangle k, Rbtree.L ix.ctx), (mangle k, Rbtree.R ix.ctx)]
        | _ => []
      | .Thash =>
        match full.attr? .thash ix.ownerName ix.field.name with
        | some (.thash _ k _ true) => [(mangle k, Ohash.hashF ix.ctx)]
        | some (.thash _ k _ false) => [(mangle k, Thash.nextF ix.ctx), (mangle k, Thash.hashF ix.ctx)]
        | _ => []
      | .Bheap =>
        match full.attr? .sortfld ix.ownerName ix.field.name with
        | some (.sortfld _ k) => [(mangle k, Bheap.idxF ix.ctx)]
        | _ => []
      | .Llist =>
        match full.attr? .xref ix.ownerName ix.field.name with
        | some (.xref ic via) =>
          let anchor? : Option CSubset.Ident :=
            if !via.isEmpty then (splitQual? via).map (fun p => mangle p.2)
            else match Cond.parse ic with
              | .ok (.fld f) | .ok (.not (.fld f)) | .ok (.cmp f _ _) => some (mangle f)
              | _ => none
          match anchor? with
          | some k => [(k, Llist.nextF ix.ctx), (k, Llist.prevF ix.ctx)]
          | none => []
        | _ => []
      | _ => []

/-- Pairs `(generatedBoolCName, companionFieldCName)` linking each generated `bool`
flag to its index's primary link/key-adjacent field so gap-packing places flags in
the same cache line as their index whenever an alignment gap is available there. -/
private def boolCompanions (ixs : List Indexed) (elemName : CSubset.Ident) :
    List (CSubset.Ident × CSubset.Ident) :=
  ixs.flatMap fun ix =>
    if ix.ctx.elem != elemName then []
    else match ix.field.reftype with
      | .Rbtree => [(Rbtree.K ix.ctx, Rbtree.L ix.ctx), (Rbtree.I ix.ctx, Rbtree.L ix.ctx)]
      | .Thash =>
        if ix.openHash then [(Ohash.inF ix.ctx, Ohash.hashF ix.ctx)]
        else [(Thash.inF ix.ctx, Thash.nextF ix.ctx)]
      | .Bheap => [(Bheap.inF ix.ctx, Bheap.idxF ix.ctx)]
      | .Llist => [(Llist.inF ix.ctx, Llist.nextF ix.ctx)]
      | _ => []

private def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

/-- Reorder generated fields of a non-pinned row struct: keep declared fields in
their exact declared relative order, place each index's hot search/link fields
immediately after its anchor/key field, group remaining non-`bool` generated fields
by descending alignment, and pack generated `bool` flags into natural alignment
gaps closest to their companion index fields (same 64-byte cache line first; any
remainder contiguous at the end). -/
private def packStructFields (env : List (CSubset.Ident × Nat × Nat))
    (declFields allFields : List (CSubset.Ident × CSubset.Ty))
    (hotPairs companions : List (CSubset.Ident × CSubset.Ident)) : List (CSubset.Ident × CSubset.Ty) :=
  let declNames := declFields.map (·.1)
  let genFields := allFields.filter (fun f => !declNames.contains f.1)
  let (anchored, rem) := declFields.foldl (fun (acc, rem) df =>
    let want := hotPairs.filterMap (fun (k, h) => if k == df.1 then some h else none)
    let picked := sortByAlignDesc env (rem.filter (fun gf => want.contains gf.1))
    let rem' := rem.filter (fun gf => !want.contains gf.1)
    (acc ++ [df] ++ picked, rem')) ([], genFields)
  let genBools := rem.filter (fun f => f.2 == .scalar .bool)
  let genRest  := sortByAlignDesc env (rem.filter (fun f => f.2 != .scalar .bool))
  let mainStream := anchored ++ genRest
  -- Compute exact byte offsets of `mainStream` and natural alignment gaps before each slot.
  -- Filling a gap of `g` bytes with `≤ g` 1-byte `bool`s never shifts any later field's offset.
  let (_, fieldOffs, gaps0) := mainStream.zipIdx.foldl
    (fun (off, foffs, gs) (f, idx) =>
      let (sz, al) := tySizeAlign env f.2
      let gap := if al ≤ 1 then 0 else (al - (off % al)) % al
      let fOff := alignUp off al
      let gs' := if gap > 0 then gs ++ [(idx, off, gap, ([] : List (CSubset.Ident × CSubset.Ty)))] else gs
      (fOff + sz, foffs ++ [(f.1, fOff)], gs')) (0, [], [])
  let targetOff? (b : CSubset.Ident × CSubset.Ty) : Option Nat :=
    (companions.find? (·.1 == b.1)).bind fun (_, comp) =>
      (fieldOffs.find? (·.1 == comp)).map (·.2)
  let tryPlace (sameLineOnly : Bool)
      (gs : List (Nat × Nat × Nat × List (CSubset.Ident × CSubset.Ty)))
      (b : CSubset.Ident × CSubset.Ty) :
      Option (List (Nat × Nat × Nat × List (CSubset.Ident × CSubset.Ty))) :=
    let t? := targetOff? b
    let bestIdx? := gs.zipIdx.foldl (fun (best : Option (Nat × Nat)) ((_, gOff, cap, _), gi) =>
      if cap == 0 then best
      else match t? with
        | none =>
          if sameLineOnly then best
          else match best with | none => some (gi, 0) | some _ => best
        | some tOff =>
          let sameCL := gOff / 64 == tOff / 64
          if sameLineOnly && !sameCL then best
          else
            let d := absDiff gOff tOff + (if sameCL then 0 else 1000000)
            match best with
            | none => some (gi, d)
            | some (_, bd) => if d < bd then some (gi, d) else best) none
    bestIdx?.map fun (bi, _) =>
      gs.zipIdx.map fun ((idx, gOff, cap, bs), gi) =>
        if gi == bi then (idx, gOff, cap - 1, bs ++ [b]) else (idx, gOff, cap, bs)
  -- Pass 1: claim same-cache-line gaps first; Pass 2: fill nearest remaining gap, else overflow.
  let (gaps1, deferred) := genBools.foldl (fun (gs, defd) b =>
    match tryPlace true gs b with
    | some gs' => (gs', defd)
    | none => (gs, defd ++ [b])) (gaps0, [])
  let (gaps2, overflow) := deferred.foldl (fun (gs, ov) b =>
    match tryPlace false gs b with
    | some gs' => (gs', ov)
    | none => (gs, ov ++ [b])) (gaps1, [])
  let placed := mainStream.zipIdx.flatMap fun (f, idx) =>
    let bs := (gaps2.find? (·.1 == idx)).map (·.2.2.2) |>.getD []
    bs ++ [f]
  placed ++ overflow

/-- Pack and co-locate non-pinned row structs that receive generated `elemFields`.
Wire/file-layout ctypes (see `pinnedCtypes`) and structs without generated element
fields keep their exact field order unchanged. -/
def packRowStructs (full : Db) (ixs : List Indexed) (emits0 : List Emit)
    (base rawStructs : List CSubset.StructDef) : List CSubset.StructDef :=
  let pinned := (pinnedCtypes full).map mangle
  let hasElem (nm : CSubset.Ident) : Bool :=
    (ixs.zip emits0).any (fun (ix, em) => ix.ctx.elem == nm && !em.elemFields.isEmpty)
  let (out, _) := rawStructs.foldl (fun (acc, env) sd =>
    let sd' :=
      if pinned.contains sd.name || !hasElem sd.name then sd
      else
        let decl := (base.find? (·.name == sd.name)).map (·.fields) |>.getD []
        let fs := packStructFields env decl sd.fields
          (hotFieldsByKey full ixs sd.name) (boolCompanions ixs sd.name)
        { sd with fields := fs }
    (acc ++ [sd'], env ++ [(sd'.name, structSizeAlign env sd'.fields)])) ([], [])
  out

/-- **The generator.** -/
def genSchema (d0 : Db) : Except String Program := do
  let d := (atreeAsRbtree d0).layoutSorted   -- card `tier4`
  match check d with
  | [] => pure ()
  | e :: _ => throw s!"schema rejected: {e}"
  -- card `t5a`: the `fconst` records (outside `check`, whose shape `LayoutWf` reads)
  match checkFconsts d.withBuiltins with
  | [] => pure ()
  | e :: _ => throw s!"schema rejected: {e}"
  let r ← match d.root with
    | some r => pure r
    | none => throw "the schema names no root ctype (amcc.root)"
  let full := d.withBuiltins
  for c in d.ctypes do
    for f in c.fields do
      if !generated f.reftype then
        throw s!"{c.name}.{f.name}: reftype {f.reftype.name} is not generated this round"
  let ixs := indexedFields full
  let xrefs ← xrefsByElem full ixs
  let unxrefOf : CSubset.Ident → Option CSubset.Ident := fun e =>
    if xrefs.any (fun p => p.1 == e) then some s!"{e}_Unxref" else none
  -- pass 1: the fields every emitter adds, then row layout packing/co-location
  let base := genStructs d
  let emits0 ← ixs.mapM (emitField full base unxrefOf)
  let rawStructs := (ixs.zip emits0).foldl (fun ss (ix, em) =>
      Templates.Layout.addFields ix.ctx.elem em.elemFields (Templates.Layout.addFields ix.ctx.owner em.ownerFields ss)) base
  let structs := emits0.flatMap (·.structs) ++ packRowStructs full ixs emits0 base rawStructs
  -- pass 2: the functions, against the final structs
  let emits ← ixs.mapM (emitField full structs unxrefOf)
  -- card `lary`: a `Lary` comes after the xrefs, as a pool does
  -- (card `inlary-rest`: and so does a counted `Inlary`)
  let isPool (ix : Indexed) : Bool := ix.field.reftype == .Tpool || ix.field.reftype == .Lary ||
    (ix.field.reftype == .Inlary && (Inlary.counted? full ix.ownerName ix.field.name).isSome)
  let pools := (ixs.zip emits).filter (fun (ix, _) => isPool ix)
  let rest := (ixs.zip emits).filter (fun (ix, _) => !isPool ix)
  let xfuns := xrefs.flatMap (fun (e, xs) => [xrefMaybeDef e xs, unxrefDef e xs])
  -- card `ssim-read`: an `i64` sorts unsigned in the ordered indexes
  for a in full.attrs do
    match a.data with
    | .sortfld c f =>
      if ((full.field? c f).map (·.arg)) == some "i64" then
        throw s!"{c}.{f}: an i64 field cannot be a sort key"
    | _ => pure ()
  -- card `ssim-read`: each `cfmt` ctype's reader and printer, then the
  -- library functions they call
  let ssim ← Templates.Ssim.gen full
  let curs := ixs.filterMap (cursEmit full)   -- card `cursors`
  let ccs ← ccmps full   -- card `t5c`
  let fcs := fconstFields full   -- card `t5a`
  let mgs ← Msgs.resolve full   -- card `t6c`
  let kfs ← Kafka.resolve full   -- card `t6c`
  let kss ← ccmpSs full   -- card `t6b`
  let p : Program :=
    { structs := structs ++ curs.flatMap (·.structs)
    , globals := [{ name := rootGlobal r, ty := .strct (mangle r) }]
    , funs := rest.flatMap (·.2.funs) ++ xfuns ++ pools.flatMap (·.2.funs)
        ++ (cascdels full ixs).filterMap (fun (ix, del) => cascdelDef ix del)   -- card `cascdel`
        ++ getOrCreates full ixs
        ++ (lrusOf full ixs).flatMap (fun (_, cfg) => Lru.funs cfg)   -- card `lru`
        ++ (winmmsOf full ixs).flatMap (fun (_, _, cfg) => Winmm.funs cfg)   -- card `winmm`
        ++ (wheelsOf full ixs).flatMap (fun (_, _, cfg) => Wheel.funs cfg)   -- card `wheel`
        ++ (rangemapsOf full ixs).flatMap (fun (_, cfg) => Rangemap.funs cfg)   -- card `rangemap`
        ++ curs.flatMap (·.funs)   -- card `cursors`
        ++ ccs.flatMap Ccmp.funs   -- card `t5c`
        ++ ssim
        ++ fcs.flatMap Fconst.defs   -- card `t5a`
        ++ T5b.funs full   -- card `t5b`
        ++ aliasReaders full ixs   -- card `t6a`
        ++ (inits full).map Init.initDef   -- card `t6a`
        ++ mgs.flatMap Msgs.defs ++ kfs.flatMap Kafka.defs   -- card `t6c`
        ++ SsimLoad.funs (mangle r) (loadsOf full ixs (xrefs.map (·.1)))   -- card `t6b`
        ++ fcmpFuns (fcmpFields full) (!kss.isEmpty)   -- card `t6b`
        ++ kss.flatMap CcmpS.funs
    , consts := fcs.flatMap Fconst.consts }
  -- card `t5a`: a constant's name is no other C name
  let cnames := p.consts.map (·.name)
  let others := p.funs.map (·.name) ++ p.globals.map (·.name)
  for n in cnames do
    if others.contains n then throw s!"fconst: the constant {n} has the name of a generated function"
  match dups cnames with
  | [] => pure ()
  | n :: _ => throw s!"fconst: two constants generate the C name {n}"
  -- `span_eq`, for a string-keyed `Thash` (card `thash-strkey`)
  -- (card `t5a`: `Fconst.Print` calls `ssim_put_u64`, its reader the span parsers)
  -- card `t5b`: an `fdec` printer calls `ssim_put_u64`
  return if ssim.isEmpty && fcs.isEmpty && (T5b.fdecs full).isEmpty then Amcc.Gen.SpanLib.withLib p else Amcc.Gen.SsimLib.withLib p

end Amcc.Gen
