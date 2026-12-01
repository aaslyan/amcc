import Amcc.Gen.Schema
import Amcc.Ssim.Schema

/-!
# The schema's Lean files

`amcc --ssim <spec> --out <dir>` writes, next to the C, what a client cites
about the generated functions (`docs/METHODOLOGY.md` §5). It holds
**instantiations only**, and `lake build` checks it (`emit` lists the files):

* `program`: each field's functions as its reftype's emitter applied to the
  field (`(Llist.emit ctx).funs`), the cross-references' written out. Written
  this way rather than as literal terms because elaborating a literal program
  was the cost (22 s for `wide.ssim`); defined as `genSchema schema` it could
  not be used, since the kernel cannot unfold `genSchema` (it reads the spec
  through `partial` functions) and `rfl` could not see which term a name
  looks up. The check file re-runs the generator and compares.
* per field of a proved reftype, in a module of its own: its context; that
  each of its functions is what `program` holds under its name (`rfl`, a
  walk comparing names — the cost now, which is why the fields are checked
  in parallel); and each call specification, the reftype's theorem applied
  to the field, the program and those facts.

Nothing in them is a proof about this schema beyond `rfl` and `decide`; if
one were needed, the generic theorem would be missing something.
-/

namespace Amcc.Gen.Statements

open CSubset

/-- `Llist`'s templates: an operation, the definition that builds it. -/
def llistOps : List (String × String) :=
  [("Insert", "insertDef"), ("Remove", "removeDef"), ("First", "firstDef"), ("Last", "lastDef"),
   ("Next", "nextDef"), ("Prev", "prevDef"), ("RemoveFirst", "removeFirstDef"), ("InLlistQ", "inQDef"),
   ("N", "nDef"), ("EmptyQ", "emptyQDef"), ("RemoveAll", "removeAllDef"), ("qLast", "qLastDef")]

/-- `Llist`'s call specifications: the operation, the theorem, whether it
takes `Valid`, and the lookups it takes. -/
def llistSpecs : List (String × String × Bool × List String) :=
  [ ("Insert", "rep_insert", true, ["Insert"])
  , ("Remove", "rep_remove", true, ["Remove"])
  , ("RemoveFirst", "rep_removeFirst", true, ["Remove", "RemoveFirst"])
  , ("First", "rep_first", false, ["First"])
  , ("Last", "rep_last", false, ["Last"])
  , ("N", "rep_n", false, ["N"])
  , ("EmptyQ", "rep_emptyQ", false, ["EmptyQ"])
  , ("Next", "rep_next", false, ["Next"])
  , ("Prev", "rep_prev", false, ["Prev"])
  , ("InLlistQ", "rep_inQ", false, ["InLlistQ"])
  , ("RemoveAll", "rep_removeAll", true, ["Remove", "RemoveFirst", "RemoveAll"])
  , ("qLast", "rep_qLast", false, ["qLast"]) ]

/-- `Rbtree`'s functions: the operation, the term that builds it from the
field's `tr` (written `T`), and whether it is internal (proved through the
API functions that call it). -/
def rbtreeOps : List (String × String × Bool) :=
  [ ("RotateLeft", "T.rotFn true", true), ("RotateRight", "T.rotFn false", true)
  , ("InsertFixup", "T.insFixFn", true), ("Place", "T.placeFn", true), ("Transplant", "T.transplantFn", true)
  , ("FirstImpl", "T.minFn", true), ("RemoveFixup", "T.delFixFn", true), ("TreeRemove", "T.removeFn", true)
  , ("LowerBound", "T.lbFn", true)
  , ("InsertImpl", "Rbtree.insertImplDef T.c", true), ("RemoveImpl", "Rbtree.removeImplDef T.c", true)
  , ("Insert", "Rbtree.insertDef T.c", false), ("Remove", "Rbtree.removeDef T.c", false)
  , ("First", "Rbtree.firstDef T.c", false), ("Last", "Rbtree.lastDef T.c", false)
  , ("Next", "Rbtree.nextDef T.c", false), ("Prev", "Rbtree.prevDef T.c", false)
  , ("InTreeQ", "Rbtree.inTreeQDef T.c", false), ("N", "Rbtree.nDef T.c", false)
  , ("EmptyQ", "Rbtree.emptyQDef T.c", false), ("FirstGe", "Rbtree.firstGeDef T.c T.kt", false)
  , ("Find", "Rbtree.findDef T.c T.key T.kt", false)
  -- card `tier4`: the rest of `amc`'s `Atree` API
  , ("ElemLt", "Rbtree.elemLtDef T.c T.key", false), ("RemoveFirst", "Rbtree.removeFirstDef T.c", false)
  , ("LastLt", "Rbtree.lastLtDef T.c T.kt", false), ("RemoveAll", "Rbtree.removeAllDef T.c", false) ]

/-- The tree functions `Rbtree.treeNamesOk` takes, in its order. -/
def rbtreeTree : List String :=
  ["RotateLeft", "RotateRight", "InsertFixup", "Place", "Transplant", "FirstImpl", "RemoveFixup",
   "TreeRemove", "LowerBound"]

/-- `Rbtree`'s call specifications: the operation, the theorem, and its
arguments after the field (`!V`: `Valid`, `!N`: the tree functions, else a
lookup). -/
def rbtreeSpecs : List (String × String × List String) :=
  [ ("Insert", "rep_insert", ["!V", "!N", "InsertImpl", "Insert"])
  , ("Remove", "rep_remove", ["!V", "!N", "RemoveImpl", "Remove"])
  , ("First", "rep_first", ["First"]), ("Last", "rep_last", ["Last"]), ("N", "rep_n", ["N"])
  , ("EmptyQ", "rep_emptyQ", ["EmptyQ"]), ("Next", "rep_next", ["Next"]), ("Prev", "rep_prev", ["Prev"])
  , ("InTreeQ", "rep_inTreeQ", ["InTreeQ"])
  , ("FirstGe", "rep_firstGe", ["!V", "!N", "FirstGe"]), ("Find", "rep_find", ["!V", "!N", "Find"])
  -- card `tier4`
  , ("ElemLt", "rep_elemLt", ["ElemLt"])
  , ("RemoveFirst", "rep_removeFirst", ["!V", "!N", "RemoveImpl", "Remove", "RemoveFirst"])
  , ("LastLt", "rep_lastLt", ["!V", "!N", "LastLt"])
  , ("RemoveAll", "rep_removeAll", ["!V", "!N", "RemoveImpl", "Remove", "RemoveFirst", "RemoveAll"]) ]

/-- `Tpool`'s call specifications: the theorem, and its arguments after the
field (`!Z`: `ZOk`, `!N`: `NextIn`, `!S`: the structs, else a lookup). -/
def tpoolSpecs : List (String × String × List String) :=
  [ ("AllocMaybe_pop", "allocMaybe_pop", ["!S", "AllocMaybe", "!Z"])
  , ("AllocMaybe_new", "allocMaybe_new", ["!S", "AllocMaybe", "!Z"])
  , ("AllocMaybe_refused", "allocMaybe_refused", ["!S", "AllocMaybe", "!Z"])
  , ("Alloc_ok", "alloc_ok", ["Alloc"])
  , ("Alloc_trap", "alloc_trap", ["Alloc"])
  , ("Reserve", "reserve_spec", ["!S", "Reserve", "!Z", "!N"]) ]

/-- `Bheap`'s functions: the operation, the term that builds it from the
field's `bh` (written `B`), and whether it is internal. -/
def bheapOps : List (String × String × Bool) :=
  [ ("Reserve", "Bheap.reserveDef B.c", false), ("AbsReserveMaybe", "Bheap.absReserveMaybeDef B.c", false)
  , ("Release", "Bheap.releaseDef B.c", false), ("Upheap", "Bheap.upheapDef B.c B.key", false)
  , ("Downheap", "Bheap.downheapDef B.c B.key", false), ("Insert", "Bheap.insertDef B.c", false)
  , ("Remove", "Bheap.removeDef B.c", false), ("First", "Bheap.firstDef B.c", false)
  , ("RemoveFirst", "Bheap.removeFirstDef B.c", false), ("InBheapQ", "Bheap.inQDef B.c", false)
  , ("N", "Bheap.nDef B.c", false)
  -- card `bheap-rest`
  , ("ElemLt", "Bheap.elemLtDef B.c B.key", false), ("ElemLtval", "Bheap.elemLtvalDef B.c B.key B.kt", false)
  , ("EmptyQ", "Bheap.emptyQDef B.c", false), ("RemoveAll", "Bheap.removeAllDef B.c", false)
  , ("Reheap", "Bheap.reheapDef B.c", false), ("ReheapFirst", "Bheap.reheapFirstDef B.c", false)
  , ("Set", "Bheap.setDef B.c B.key B.kt B.cond", false), ("SetIfBetter", "Bheap.setIfBetterDef B.c B.kt", false)
  , ("Dealloc", "Bheap.deallocDef B.c", false) ]

/-- `Bheap`'s call specifications: the operation, the theorem (in
`BheapC.Bh`), and its arguments after the field (`!V`: `Valid`, else a
lookup). -/
def bheapSpecs : List (String × String × List String) :=
  [ ("Reserve", "reserve_spec", ["!V", "Reserve"])
  , ("AbsReserveMaybe", "absReserveMaybe_spec", ["!V", "AbsReserveMaybe"])
  , ("Release", "release_spec", ["!V", "Release"])
  , ("Insert", "insert_spec", ["!V", "Insert", "Reserve", "Upheap"])
  , ("InsertReserved", "insert_reserved", ["!V", "Insert", "Reserve", "Upheap"])
  , ("Remove", "remove_spec", ["!V", "Remove", "Upheap", "Downheap"]), ("First", "first_spec", ["First"])
  , ("RemoveFirst", "removeFirst_spec", ["!V", "RemoveFirst", "First", "Remove", "Upheap", "Downheap"])
  , ("N", "n_spec", ["N"]), ("InBheapQ", "inBheapQ_spec", ["InBheapQ"])
  -- card `bheap-rest`
  , ("Upheap", "upheap_spec", ["!V", "Upheap"]), ("Downheap", "downheap_spec", ["!V", "Downheap"])
  , ("EmptyQ", "emptyQ_spec", ["EmptyQ"]), ("ElemLt", "elemLt_spec", ["ElemLt"])
  , ("ElemLtval", "elemLtval_spec", ["ElemLtval"]), ("RemoveAll", "removeAll_spec", ["!V", "RemoveAll"])
  , ("ReheapIn", "reheap_in", ["!V", "Reheap", "Upheap", "Downheap"])
  , ("ReheapNew", "reheap_new", ["!V", "Reheap", "Insert", "Reserve", "Upheap"])
  , ("FirstTop", "first_top", ["First"])
  , ("ReheapFirst", "reheapFirst_spec", ["!V", "ReheapFirst", "Reheap", "Upheap", "Downheap"])
  , ("ReheapFirstEmpty", "reheapFirst_empty", ["ReheapFirst"])
  , ("SetIn", "set_in", ["!V", "Set", "Reheap", "Upheap", "Downheap", "Remove"])
  , ("SetNew", "set_new", ["!V", "Set", "Reheap", "Insert", "Reserve", "Upheap", "Remove"])
  , ("SetIfBetterIn", "setIfBetter_in", ["!V", "SetIfBetter", "ElemLtval", "Set", "Reheap", "Upheap", "Downheap", "Remove"])
  , ("SetIfBetterNew", "setIfBetter_new", ["!V", "SetIfBetter", "Set", "Reheap", "Insert", "Reserve", "Upheap", "Remove"])
  , ("Dealloc", "dealloc_spec", ["!V", "Dealloc", "RemoveAll"]) ]

/-- `Thash`'s functions: the operation and the term that builds it from the
field's `th` (written `T`). -/
def thashOps : List (String × String) :=
  [ ("Hash", "Thash.hashDef T.c T.kt"), ("AbsReserve", "Thash.absReserveDef T.c"), ("Reserve", "Thash.reserveDef T.c")
  , ("AbsReserveMaybe", "Thash.absReserveMaybeDef T.c"), ("Release", "Thash.releaseDef T.c")
  , ("InsertMaybe", "Thash.insertMaybeDef T.c T.key"), ("Find", "Thash.findDef T.c T.key T.kt")
  , ("Remove", "Thash.removeDef T.c"), ("N", "Thash.nDef T.c"), ("InHashQ", "Thash.inHashQDef T.c")
  -- card `thash-rest`
  , ("EmptyQ", "Thash.emptyQDef T.c"), ("FindX", "Thash.findXG T.c (.scalar T.kt)")
  , ("FindRemove", "Thash.findRemoveG T.c (.scalar T.kt)") ]

/-- A string-keyed `Thash`'s functions (card `thash-strkey`), from the field's
`th` (written `T`, a `ThashC.G`) and its key field's name (written `@K`). -/
def thashStrOps : List (String × String) :=
  [ ("Hash", "Thash.hashStrDef T.c"), ("AbsReserve", "Thash.absReserveDef T.c"), ("Reserve", "Thash.reserveDef T.c")
  , ("AbsReserveMaybe", "Thash.absReserveMaybeDef T.c"), ("Release", "Thash.releaseDef T.c")
  , ("InsertMaybe", "Thash.insertMaybeStrDef T.c @K"), ("Find", "Thash.findStrDef T.c @K")
  , ("Remove", "Thash.removeDef T.c"), ("N", "Thash.nDef T.c"), ("InHashQ", "Thash.inHashQDef T.c")
  -- card `thash-rest`
  , ("EmptyQ", "Thash.emptyQDef T.c"), ("FindX", "Thash.findXG T.c .span"), ("FindRemove", "Thash.findRemoveG T.c .span") ]

/-- The key field and `rpascal` capacity of a string-keyed `Thash`, mangled. -/
def strKeyInfoOf (d : Dmmeta.Db) (ix : Indexed) : Option (CSubset.Ident × Nat) :=
  if ix.openHash then none
  else (Dmmeta.thashStrKey? d ix.ownerName ix.field.name).map fun (k, n) => (Dmmeta.mangle k, n)

/-- The key field of a string-keyed `Thash`, mangled. -/
def strKeyOf (d : Dmmeta.Db) (ix : Indexed) : Option CSubset.Ident :=
  (strKeyInfoOf d ix).map (·.1)

/-- A chained `Thash` stated through `ThashC.G` (its field's `th` is a `G`):
a string key, or `unique:N` (card `thash-nonunique`). -/
def isGHash (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  ix.field.reftype == .Thash && !ix.openHash &&
    ((strKeyOf d ix).isSome || !d.thashUnique ix.ownerName ix.field.name)

def isNuHash (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  ix.field.reftype == .Thash && !ix.openHash && !d.thashUnique ix.ownerName ix.field.name

/-- `Thash`'s call specifications: the operation, the theorem (in
`ThashC.Th`), and its arguments after the field (`!V`: `Valid`, else a
lookup). -/
def thashSpecs : List (String × String × List String) :=
  [ ("Find", "find_spec", ["Find", "Hash"]), ("Remove", "remove_spec", ["!V", "Remove"])
  , ("AbsReserve", "absReserve_spec", ["!V", "AbsReserve"]), ("Reserve", "reserve_spec", ["!V", "Reserve", "AbsReserve"])
  , ("AbsReserveMaybe", "absReserveMaybe_spec", ["!V", "AbsReserveMaybe"]), ("Release", "release_spec", ["!V", "Release"])
  , ("InsertMaybe", "insertMaybe_spec", ["!V", "InsertMaybe", "Hash", "Reserve", "AbsReserve"])
  , ("InsertMaybeReserved", "insertMaybe_reserved", ["!V", "InsertMaybe", "Hash", "Reserve", "AbsReserve"])
  , ("N", "n_spec", ["N"]), ("InHashQ", "inHashQ_spec", ["InHashQ"])
  -- card `thash-rest`
  , ("EmptyQ", "emptyQ_spec", ["EmptyQ"]), ("FindX", "findX_spec", ["FindX", "Find", "Hash"])
  , ("FindRemove", "findRemove_spec", ["!V", "FindRemove", "Find", "Hash", "Remove"]) ]

/-- The open `Thash`'s functions (`Amcc/Gen/Ohash.lean`), from the field's
`oh` (written `T`). -/
def ohashOps : List (String × String) :=
  [ ("Hash", "Thash.hashDef T.c T.kt"), ("AbsReserve", "Ohash.absReserveDef T.c"), ("Reserve", "Ohash.reserveDef T.c")
  , ("AbsReserveMaybe", "Ohash.absReserveMaybeDef T.c"), ("Release", "Ohash.releaseDef T.c")
  , ("InsertMaybe", "Ohash.insertMaybeDef T.c T.key"), ("Find", "Ohash.findDef T.c T.key T.kt")
  , ("Remove", "Ohash.removeDef T.c"), ("N", "Ohash.nDef T.c"), ("InHashQ", "Ohash.inHashQDef T.c") ]

/-- The open `Thash`'s call specifications, in `OhashC.Oh` (`!Z`: the
program's zero slot, `SlotZero`). -/
def ohashSpecs : List (String × String × List String) :=
  [ ("Find", "find_spec", ["Find", "Hash"]), ("Remove", "remove_spec", ["!V", "Remove"])
  , ("AbsReserve", "absReserve_spec", ["!V", "AbsReserve", "!Z"])
  , ("Reserve", "reserve_spec", ["!V", "Reserve", "AbsReserve", "!Z"])
  , ("AbsReserveMaybe", "absReserveMaybe_spec", ["!V", "AbsReserveMaybe", "!Z"])
  , ("Release", "release_spec", ["!V", "Release"])
  , ("InsertMaybe", "insertMaybe_spec", ["!V", "InsertMaybe", "Hash", "Reserve", "AbsReserve", "!Z"])
  , ("InsertMaybeReserved", "insertMaybe_reserved", ["!V", "InsertMaybe", "Hash", "Reserve", "AbsReserve", "!Z"])
  , ("N", "n_spec", ["N"]), ("InHashQ", "inHashQ_spec", ["InHashQ"]) ]

def pr {α : Type} [Repr α] (a : α) : String := (repr a).pretty 1000000

/-- The generated function a stated fact is about, when its name is not the
function's: a second fact about the same call. -/
def opFun : String → String
  | "AllocRoom" => "Alloc"
  | "InsertReserved" => "Insert"
  | "InsertMaybeReserved" => "InsertMaybe"
  | "SetarySelf" => "Setary"   -- card `tary-rest`
  -- card `tier3-last`
  | "AddaryAlias" => "Addary"
  | "InsaryAlias" => "Insary"
  | "Setary2Alias" => "Setary2"
  -- card `bheap-rest`
  | "ReheapIn" | "ReheapNew" => "Reheap"
  | "FirstTop" => "First"
  | "ReheapFirstEmpty" => "ReheapFirst"
  | "SetIn" | "SetNew" => "Set"
  | "SetIfBetterIn" | "SetIfBetterNew" => "SetIfBetter"
  | op => op

/-- The reftype and operation behind a generated function. -/
def origin (ixs : List Indexed) (f : Ident) : String :=
  match ixs.find? (fun ix => f.startsWith (ix.ctx.owner ++ "_" ++ ix.ctx.fld ++ "_")) with
  | some ix => s!"{ix.field.reftype.name} `{ix.ownerName}.{ix.field.name}`, operation `{f.drop (ix.ctx.owner.length + ix.ctx.fld.length + 2)}`"
  | none =>
    if f.endsWith "_XrefMaybe" then "xref: insert into every index whose `inscond` holds, all or nothing"
    else if f.endsWith "_Unxref" then "xref: remove from every index, clear the `via`s"
    else "—"

/-- A field's prefix in the file. -/
def tag (ix : Indexed) : String := s!"{ix.ctx.owner}_{ix.ctx.fld}"

/-- The bound of an `Inlary` of a ctype (`none`: of a scalar, or unbounded). -/
def inlaryBound (d : Dmmeta.Db) (ix : Indexed) : Option Nat :=
  match (d.find? ix.field.arg).bind Dmmeta.Ctype.scalar, d.inlaryMax? ix.ownerName ix.field.name with
  | none, some n => some n
  | _, _ => none

/-- The capacity of an `rpascal` `Smallstr` field (`none`: a padded one,
which has no operations). -/
def smallstrLen (d : Dmmeta.Db) (ix : Indexed) : Option Nat :=
  match d.smallstr? ix.ownerName ix.field.name with
  | some (n, .rpascal, _, _) => some n
  | _ => none

/-- `Smallstr`'s functions for the field tagged `t` of capacity `n`: the
operation and the term that builds it. -/
def smallstrOps (t : String) (n : Nat) : List (String × String) :=
  let nm := s!"(Templates.Smallstr.names ctx_{t}.owner ctx_{t}.fld)"
  [ ("Init", s!"Templates.Smallstr.initDef {nm} ctx_{t}.owner")
  , ("N", s!"Templates.Smallstr.sizeDef {nm} ctx_{t}.owner")
  , ("Max", s!"Templates.Smallstr.maxDef {nm} {n}")
  , ("Add", s!"Templates.Smallstr.addDef {nm} ctx_{t}.owner ctx_{t}.fld {n}")
  -- card `smallstr-strptr`
  , ("Getary", s!"Templates.Smallstr.getaryDef {nm} ctx_{t}.owner ctx_{t}.fld")
  , ("SetStrptr", s!"Templates.Smallstr.setStrptrDef {nm} ctx_{t}.owner ctx_{t}.fld {n}")
  , ("AddStrptr", s!"Templates.Smallstr.addStrptrDef {nm} ctx_{t}.owner ctx_{t}.fld {n}") ]

/-! ### `Ptrary`'s functions (card `ptrary`) -/

/-- `Ptrary`'s functions for a field of uniqueness `u`: the operation and the
term that builds it from the field's `pa` (written `P`). -/
def ptraryOps (u : Bool) : List (String × String) :=
  [ ("Reserve", "Ptrary.reserveDef P.c"), ("Insert", "Ptrary.insertDef P.c P.uniq") ]
  ++ (if u then [("InsertMaybe", "Ptrary.insertMaybeDef P.c")] else [("ScanInsertMaybe", "Ptrary.scanInsertMaybeDef P.c")])
  ++ [ ("Remove", "Ptrary.removeDef P.c P.uniq"), ("RemoveAll", "Ptrary.removeAllDef P.c P.uniq")
     , ("Find", "Ptrary.findDef P.c"), ("qFind", "Ptrary.qFindDef P.c"), ("qLast", "Ptrary.qLastDef P.c")
     , ("N", "Ptrary.nDef P.c"), ("EmptyQ", "Ptrary.emptyQDef P.c") ]
  ++ (if u then [("InAryQ", "Ptrary.inAryQDef P.c")] else [])

/-! ### A heap-like `Ptrary`'s functions (card `ptrary-rest`) -/

/-- A heap-like `Ptrary`'s functions: the operation and the term that builds
it from the field's `ph` (written `P`). -/
def ptraryHOps : List (String × String) :=
  [ ("Reserve", "Ptrary.reserveDef P.c"), ("Insert", "PtraryHeap.insertDef P.c")
  , ("InsertMaybe", "Ptrary.insertMaybeDef P.c"), ("Remove", "PtraryHeap.removeDef P.c")
  , ("RemoveAll", "Ptrary.removeAllDef P.c true"), ("Find", "Ptrary.findDef P.c"), ("qFind", "Ptrary.qFindDef P.c")
  , ("qLast", "Ptrary.qLastDef P.c"), ("N", "Ptrary.nDef P.c"), ("EmptyQ", "Ptrary.emptyQDef P.c")
  , ("InAryQ", "Ptrary.inAryQDef P.c"), ("First", "PtraryHeap.firstDef P.c"), ("Last", "PtraryHeap.lastDef P.c")
  , ("RemoveFirst", "PtraryHeap.removeFirstDef P.c"), ("RemoveLast", "PtraryHeap.removeLastDef P.c") ]

/-- Whether a `Ptrary` field is heap-like. -/
def isHeapPtrary (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  ix.field.reftype == .Ptrary && d.ptraryHeap ix.ownerName ix.field.name
/-! ### card `varlen`: a `Varlen` tail's five functions -/

/-- The capacity of a `Varlen` field. -/
def varlenCap (d : Dmmeta.Db) (ix : Indexed) : Nat :=
  Templates.Varlen.capOf d ix.ownerName ix.field.name

/-- `Varlen`'s functions for the field tagged `t` of capacity `n`. -/
def varlenOps (t : String) (n : Nat) : List (String × String) :=
  let nm := s!"(Templates.Varlen.names ctx_{t}.owner ctx_{t}.fld)"
  [ ("Init", s!"Templates.Varlen.initDef {nm} ctx_{t}.owner")
  , ("N", s!"Templates.Varlen.sizeDef {nm} ctx_{t}.owner")
  , ("Addr", s!"Templates.Varlen.addrDef {nm} ctx_{t}.owner ctx_{t}.fld")
  , ("Getary", s!"Templates.Varlen.getaryDef {nm} ctx_{t}.owner ctx_{t}.fld")
  , ("ReadStrptrMaybe", s!"Templates.Varlen.readStrptrDef {nm} ctx_{t}.owner ctx_{t}.fld {n}") ]

/-! ### card `fbuf`: a byte buffer's functions -/

/-- A `Fbuf` field's kind, capacity and direction (`none`: not generated). -/
def fbufOf (d : Dmmeta.Db) (ix : Indexed) : Option (Templates.Fbuf.Kind × Nat × Bool) :=
  (Templates.Fbuf.resolve d ix.ownerName ix.field).toOption

def fbufKindTerm : Templates.Fbuf.Kind → String
  | .bytebuf => "Templates.Fbuf.Kind.bytebuf"
  | .linebuf => "Templates.Fbuf.Kind.linebuf"

/-- `Fbuf`'s functions for the field tagged `t`. -/
def fbufOps (t : String) (k : Templates.Fbuf.Kind) (n : Nat) (input : Bool) : List (String × String) :=
  let nm := s!"(Templates.Fbuf.names ctx_{t}.owner ctx_{t}.fld)"
  let o := s!"ctx_{t}.owner"
  let kt := fbufKindTerm k
  [ ("Init", s!"Templates.Fbuf.initDef {nm} {o}"), ("Max", s!"Templates.Fbuf.maxDef {nm} {n}")
  , ("N", s!"Templates.Fbuf.sizeDef {nm} {o}"), ("RemoveAll", s!"Templates.Fbuf.removeAllDef {nm} {o}")
  , ("Shift", s!"Templates.Fbuf.shiftDef {nm} {o}"), ("SkipBytes", s!"Templates.Fbuf.skipBytesDef {nm} {o}")
  , ("SkipMsg", s!"Templates.Fbuf.skipMsgDef {nm} {o} {kt}")
  , ("WriteAll", s!"Templates.Fbuf.writeAllDef {nm} {o} {n}") ] ++
  (if input then
    [ ("ScanMsg", s!"Templates.Fbuf.scanMsgDef {nm} {o} {kt} {n}")
    , ("GetMsg", s!"Templates.Fbuf.getMsgDef {nm} {o}"), ("Msg", s!"Templates.Fbuf.msgDef {nm} {o}") ]
  else [])
/-- `Lary`'s functions for the field tagged `t` (card `lary`), with its
element's `Unxref` if it has xrefs: the operation and the term. -/
def laryOps (t : String) (unx : Option String) : List (String × String × Bool) :=
  [ ("N", s!"Lary.nDef ctx_{t}"), ("EmptyQ", s!"Lary.emptyQDef ctx_{t}"), ("qFind", s!"Lary.qFindDef ctx_{t}")
  , ("Find", s!"Lary.findDef ctx_{t}"), ("Last", s!"Lary.lastDef ctx_{t}"), ("AllocMem", s!"Lary.allocMemDef ctx_{t}")
  , ("AllocMaybe", s!"Lary.allocMaybeDef ctx_{t} structs"), ("Alloc", s!"Tpool.allocDef ctx_{t}")
  , ("RemoveLast", s!"Lary.removeLastDef ctx_{t} ({pr unx})"), ("RemoveAll", s!"Lary.removeAllDef ctx_{t} ({pr unx})") ].map
    (fun (op, tm) => (op, tm, false))

/-! ### card `inlary-rest`: `Max`, and the counted `Inlary` -/

/-- A counted `Inlary`'s functions for the field tagged `t`, bound `n`, with
its element's `Unxref` if it has xrefs (card `inlary-rest`). -/
def inlaryVarOps (t : String) (n : Nat) (unx : Option String) : List (String × String × Bool) :=
  [ ("Max", s!"Inlary.maxDef ctx_{t} {n}"), ("N", s!"Inlary.nVDef ctx_{t}"), ("EmptyQ", s!"Inlary.emptyQDef ctx_{t}")
  , ("Find", s!"Inlary.findVDef ctx_{t}"), ("qFind", s!"Inlary.qFindDef ctx_{t}")
  , ("AllocMem", s!"Inlary.allocMemDef ctx_{t} {n}"), ("AllocMaybe", s!"Inlary.allocMaybeDef ctx_{t} structs")
  , ("Alloc", s!"Tpool.allocDef ctx_{t}"), ("RemoveLast", s!"Inlary.removeLastDef ctx_{t} ({pr unx})")
  , ("RemoveAll", s!"Inlary.removeAllDef ctx_{t} ({pr unx})"), ("rowid_Get", s!"Inlary.rowidGetDef ctx_{t} {n}") ].map
    (fun (op, tm) => (op, tm, false))

/-- Whether an `Inlary` field is counted (`min < max`; card `inlary-rest`). -/
def inlaryCounted (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  ix.field.reftype == .Inlary && (Inlary.counted? d ix.ownerName ix.field.name).isSome

/-- A counted `Inlary`'s call specifications (card `inlary-rest`): the name,
the theorem, and its arguments after the field and the bound (`!S`: `structs`
before the bound, `!Z`: `ZOk`, `!U`: the element's `Unxref`, else a lookup). -/
def inlaryVarSpecs (xr : Bool) : List (String × String × List String) :=
  [ ("Max", "max_spec", ["Max"]), ("N", "nV_spec", ["N"]), ("EmptyQ", "emptyQ_spec", ["EmptyQ"])
  , ("Find", "findV_spec", ["Find"]), ("rowid_Get", "rowidGet_spec", ["rowid_Get"])
  , ("AllocMem", "allocMem_spec", ["AllocMem"])
  , ("AllocMaybe", "allocMaybe_spec", ["!S", "AllocMaybe", "AllocMem", "!Z"])
  , ("Alloc", "alloc_spec", ["!S", "Alloc", "AllocMaybe", "AllocMem", "!Z"]) ] ++
  (if xr then
    [ ("RemoveLast", "removeLast_after", ["!U", "RemoveLast", "qFind"])
    , ("RemoveLastEmpty", "removeLast_empty", ["!U", "RemoveLast"])
    , ("RemoveAll", "removeAll_after", ["!U", "RemoveAll", "RemoveLast", "qFind"]) ]
  else
    [ ("RemoveLast", "removeLast_spec", ["RemoveLast"]), ("RemoveAll", "removeAll_spec", ["RemoveAll"]) ])

/-! ### The rest of `Tary` (card `tary-rest`) -/

/-- The functions of card `tary-rest`, after the `Tary` core's (`Setary`
for a row-owned field only). -/
def taryRestOps (t : String) (rowOwned : Bool) : List (String × String × Bool) :=
  ([ ("EmptyQ", s!"Tary.emptyQDef ctx_{t}"), ("Max", s!"Tary.maxDef ctx_{t}"), ("Last", s!"Tary.lastDef ctx_{t}")
   , ("qLast", s!"Tary.qLastDef ctx_{t}"), ("RemoveLast", s!"Tary.removeLastDef ctx_{t}")
   , ("Remove", s!"Tary.removeDef ctx_{t} structs"), ("AllocN", s!"Tary.allocNDef ctx_{t}")
   , ("AllocNVal", s!"Tary.allocNValDef ctx_{t} structs"), ("AllocNAt", s!"Tary.allocNAtDef ctx_{t} structs")
   , ("AllocAt", s!"Tary.allocAtDef ctx_{t}") ]
   ++ (if rowOwned then [("Setary", s!"Tary.setaryDef ctx_{t} structs")] else [])).map
    (fun (op, tm) => (op, tm, false))

/-- card `tier3-last`: `Tary`'s element-span functions (`Setary2` for a
row-owned field only). -/
def tarySpanOps (t : String) (rowOwned : Bool) : List (String × String × Bool) :=
  ([ ("Getary", s!"Tary.getaryDef ctx_{t}"), ("Addary", s!"Tary.addaryDef ctx_{t} structs")
   , ("Insary", s!"Tary.insaryDef ctx_{t} structs") ]
   ++ (if rowOwned then [("Setary2", s!"Tary.setary2Def ctx_{t}")] else [])).map
    (fun (op, tm) => (op, tm, false))
/-- card `tier5-triage`: a bit set's functions (`OrBits`/`ClearBits` off the root). -/
def bitsetOps (t : String) (offRoot : Bool) : List (String × String × Bool) :=
  ([("N", "nDef"), ("Nbits", "nbitsDef"), ("qGetBit", "qGetBitDef"), ("GetBit", "getBitDef"),
    ("qSetBit", "qSetBitDef"), ("SetBit", "setBitDef"), ("qClearBit", "qClearBitDef"),
    ("ClearBit", "clearBitDef"), ("qSetBitVal", "qSetBitValDef"), ("qOrBitVal", "qOrBitValDef"),
    ("BitsEmptyQ", "bitsEmptyQDef"), ("ClearBitsAll", "clearBitsAllDef")]
   ++ (if offRoot then [("OrBits", "orBitsDef"), ("ClearBits", "clearBitsDef")] else [])
   ++ [("Sum1s", "sum1sDef"), ("Sup", "supDef")]).map (fun (op, dn) => (op, s!"Bitset.{dn} bs_{t}", false))

/-- card `tier3-small`: a `Ptr` under an xref (`Ptr.emitX`). -/
def ptrIndexed (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  ix.field.reftype == .Ptr && (d.attr? .xref ix.ownerName ix.field.name).isSome

/-! ### card `t5c`: a sorted `Ptrary`, a `ccmp` ctype -/

/-- A sorted `Ptrary`'s functions (`Gen/Sort.lean`), for the field tagged `t`. -/
def sortOps (t : String) (so : Sort.St) : List (String × String × Bool) :=
  ([("Swap", "swapDef"), ("Rotleft", "rotleftDef"), ("Lt", "ltDef"), ("SortedQ", "sortedQDef")].map
      (fun (op, dn) => (op, s!"Sort.{dn} so_{t}", false)))
  ++ (if Sort.needIns so then [("IntInsertionSort", s!"Sort.intInsertionSortDef so_{t}", false),
        ("InsertionSort", s!"Sort.sortDef so_{t} \"InsertionSort\"", false)] else [])
  ++ (if Sort.needHeap so then [("HeapSort", s!"Sort.sortDef so_{t} \"HeapSort\"", false)] else [])
  ++ (if Sort.needQuick so then [("QuickSort", s!"Sort.sortDef so_{t} \"QuickSort\"", false)] else [])

/-- A sorted `Ptrary`'s sort, when it has one. -/
def sortOfIx (d : Dmmeta.Db) (ix : Indexed) : Option Sort.St :=
  if ix.field.reftype == .Ptrary && !d.ptraryHeap ix.ownerName ix.field.name then sortOf d ix else none

/-- The `ccmp` ctypes (`Gen/Ccmp.lean`), as the generator resolves them. -/
def ccmpCs (d : Dmmeta.Db) : List Ccmp.Cc := (ccmps d).toOption.getD []

/-- A `ccmp` ctype's functions: the operation and the term. -/
def ccmpOps (cc : Ccmp.Cc) : List (String × String) :=
  let n := s!"cc_{cc.name}"
  [("Cmp", s!"Ccmp.cmpDef {n}"), ("Eq", s!"Ccmp.eqDef {n}")]
  ++ (if cc.order then [("Lt", s!"Ccmp.ltDef {n}"), ("Update", s!"Ccmp.updateDef {n}")] else [])
  ++ (if cc.minmax then [("Min", s!"Ccmp.minDef {n}"), ("Max", s!"Ccmp.maxDef {n}"),
        ("UpdateMin", s!"Ccmp.updateMinDef {n}"), ("UpdateMax", s!"Ccmp.updateMaxDef {n}")] else [])
  ++ (if cc.hash then [("Hash", s!"Ccmp.hashDef {n}")] else [])

/-- A `ccmp` ctype's section: the lookups, `Valid`, and each call
specification instantiated (`Gen/CcmpProof.lean`). -/
def ccmpSection (cc : Ccmp.Cc) : String := Id.run do
  let c := cc.name
  let n := s!"cc_{c}"
  let mut out := s!"/-! ## `{c}` (`ccmp`): compared field by field -/\n\n"
  out := out ++ s!"theorem {c}_valid : Ccmp.Cc.Valid {n} := by decide\n\n"
  for (op, tm) in ccmpOps cc do
    out := out ++ s!"theorem {c}_lk_{op} : lookupFun program ({n}.fn {op.quote}) = .ok ({tm}) := by rfl\n"
  out := out ++ "\n"
  for (op, _) in ccmpOps cc do
    let thm := (op.take 1).toLower ++ op.drop 1 ++ "_spec"
    let v := if op == "Update" || op == "UpdateMin" || op == "UpdateMax" then s!" {c}_valid" else ""
    let term := s!"@Ccmp.{thm} {n} program{v} {c}_lk_{op}"
    out := out ++ s!"/-- `{c}_{op}`: `Ccmp.{thm}` for this ctype. -/
theorem {c}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-! ### card `t6a`: a bit set's `bitcurs` -/

/-- The cursor's four functions. -/
def bitcursOps (t : String) : List (String × String × Bool) :=
  [("Reset", "resetDef"), ("ValidQ", "validQDef"), ("Access", "accessDef"), ("Next", "nextDef")].map
    (fun (op, dn) => (s!"bitcurs_{op}", s!"Bitcurs.{dn} bs_{t}", false))

/-! ### card `t6a`: `Alias` -/

/-- An alias's functions; the reader when the source has one. -/
def aliasOps (d : Dmmeta.Db) (ix : Indexed) : List (String × String × Bool) :=
  let t := tag ix
  [("Get", s!"Alias.getDef al_{t}", false), ("Set", s!"Alias.setDef al_{t}", false)]
  ++ (if aliasReads d ix then [("ReadStrptrMaybe", s!"Alias.readDef al_{t}", false)] else [])

/-- `Ufind`'s operations (card `ufind`). -/
def ufindOps : List (String × String) :=
  [("Insert", "insertDef"), ("Root", "rootDef"), ("Find", "findDef"),
   ("Union", "unionDef"), ("SameQ", "sameQDef"), ("ClassN", "classNDef"),
   ("N", "nDef"), ("NClass", "nclassDef")]

/-- A proved field: its reftype and, per generated function, the operation,
the term the program holds, and whether it is internal. -/
structure Proved where
  ix : Indexed
  rt : Dmmeta.Reftype
  ops : List (String × String × Bool)

def proved (d : Dmmeta.Db) (ixs : List Indexed) : List Proved :=
  ixs.filterMap fun ix =>
    let t := tag ix
    match ix.field.reftype with
    | .Llist => some ⟨ix, .Llist, llistOps.map (fun (op, dn) => (op, s!"Llist.{dn} ctx_{t}", false))⟩
    | .Ufind => some ⟨ix, .Ufind, ufindOps.map (fun (op, dn) => (op, s!"Ufind.{dn} ctx_{t}", false))⟩
    | .Rbtree => some ⟨ix, .Rbtree, rbtreeOps.map (fun (op, tm, i) => (op, tm.replace "T." s!"tr_{t}.", i))⟩
    | .Thash =>
      if ix.openHash then some ⟨ix, .Thash, ohashOps.map (fun (op, tm) => (op, tm.replace "T." s!"oh_{t}.", false))⟩
      else
        let nu := isNuHash d ix
        let fixIns (ops : List (String × String)) (tm : String) : List (String × String) :=
          if nu then ops.map (fun (op, x) => if op == "InsertMaybe" then (op, tm) else (op, x)) else ops
        match strKeyOf d ix with
        | some k => some ⟨ix, .Thash, (fixIns thashStrOps "Thash.insertMaybeNuStrDef T.c @K").map (fun (op, tm) =>
            (op, (tm.replace "T." s!"th_{t}.").replace "@K" k.quote, false))⟩
        | none =>
          let T := if nu then s!"thg_{t}." else s!"th_{t}."
          some ⟨ix, .Thash, (fixIns thashOps "Thash.insertMaybeNuDef T.c T.key").map (fun (op, tm) =>
            (op, tm.replace "T." T, false))⟩
    | .Tpool =>
      let xrefs := (xrefsByElem d ixs).toOption.getD []
      let unx : Option String := if xrefs.any (fun q => q.1 == ix.ctx.elem) then some s!"{ix.ctx.elem}_Unxref" else none
      some ⟨ix, .Tpool, [("AllocMaybe", s!"Tpool.allocMaybeDef ctx_{t} structs", false),
        ("Alloc", s!"Tpool.allocDef ctx_{t}", false), ("Delete", s!"Tpool.deleteDef ctx_{t} ({pr unx})", false),
        ("Reserve", s!"Tpool.reserveDef ctx_{t}", false)]⟩
    | .Bheap => some ⟨ix, .Bheap, bheapOps.map (fun (op, tm, i) => (op, tm.replace "B." s!"bh_{t}.", i))⟩
    | .Ptr => some ⟨ix, .Ptr, [("Get", s!"Ptr.getDef ctx_{t}", false), ("Set", s!"Ptr.setDef ctx_{t}", false)]
        -- card `tier3-small`: under an xref, the index's two functions
        ++ (if ptrIndexed d ix then [("InsertMaybe", s!"Ptr.insertMaybeDef ctx_{t}", false),
          ("Remove", s!"Ptr.removeDef ctx_{t}", false)] else [])⟩
    -- card `tier3-small`
    | .Bitfld => some ⟨ix, .Bitfld, [("Get", s!"Bitfld.getDef bf_{t}", false), ("Set", s!"Bitfld.setDef bf_{t}", false)]⟩
    -- card `tier4`
    | .Charset => some ⟨ix, .Charset, [("Match", s!"Charset.matchDef ctx_{t} cs_{t}", false)]⟩
    | .Tary => some ⟨ix, .Tary, [("AbsReserve", s!"Tary.absReserveDef ctx_{t} structs", false),
        ("Reserve", s!"Tary.reserveDef ctx_{t}", false),
        ("AbsReserveMaybe", s!"Tary.absReserveMaybeDef ctx_{t} structs", false),
        ("Alloc", s!"Tary.allocDef ctx_{t} structs", false),
        ("N", s!"Tary.nDef ctx_{t}", false), ("qFind", s!"Tary.qFindDef ctx_{t}", false),
        ("Find", s!"Tary.findDef ctx_{t}", false), ("RemoveAll", s!"Tary.removeAllDef ctx_{t}", false),
        ("Release", s!"Tary.releaseDef ctx_{t}", false)]
        ++ taryRestOps t ix.ctx.glob.isNone
        ++ tarySpanOps t ix.ctx.glob.isNone⟩   -- card `tier3-last`
    -- card `lary`
    | .Lary =>
      let xrefs := (xrefsByElem d ixs).toOption.getD []
      let unx : Option String := if xrefs.any (fun q => q.1 == ix.ctx.elem) then some s!"{ix.ctx.elem}_Unxref" else none
      some ⟨ix, .Lary, laryOps t unx⟩
    | .Inlary =>
      -- card `inlary-rest`: a counted `Inlary`'s functions
      if inlaryCounted d ix then
        let xrefs := (xrefsByElem d ixs).toOption.getD []
        let unx : Option String := if xrefs.any (fun q => q.1 == ix.ctx.elem) then some s!"{ix.ctx.elem}_Unxref" else none
        (inlaryBound d ix).map fun n => ⟨ix, .Inlary, inlaryVarOps t n unx⟩
      else
      (inlaryBound d ix).map fun n => ⟨ix, .Inlary, [("Find", s!"Inlary.findDef ctx_{t} {n}", false),
        ("qFind", s!"Inlary.qFindDef ctx_{t}", false), ("N", s!"Inlary.nDef ctx_{t} {n}", false),
        ("Max", s!"Inlary.maxDef ctx_{t} {n}", false)]⟩   -- card `inlary-rest`: `Max`
    | .Smallstr =>
      (smallstrLen d ix).map fun n =>
        ⟨ix, .Smallstr, (smallstrOps t n).map (fun (op, tm) => (op, tm, false))⟩
    -- card `ptrary`
    | .Ptrary =>
      let u := d.ptraryUnique ix.ownerName ix.field.name
      -- card `ptrary-rest`: heap-like
      if d.ptraryHeap ix.ownerName ix.field.name then
        some ⟨ix, .Ptrary, ptraryHOps.map (fun (op, tm) => (op, tm.replace "P." s!"ph_{t}.", false))⟩ else
      some ⟨ix, .Ptrary, (ptraryOps u).map (fun (op, tm) => (op, tm.replace "P." s!"pa_{t}.", false))
        ++ ((sortOfIx d ix).map (sortOps t)).getD []⟩   -- card `t5c`
    -- card `varlen`
    | .Varlen => some ⟨ix, .Varlen, (varlenOps t (varlenCap d ix)).map (fun (op, tm) => (op, tm, false))⟩
    -- card `fbuf`
    | .Fbuf => (fbufOf d ix).map fun (k, n, i) =>
        ⟨ix, .Fbuf, (fbufOps t k n i).map (fun (op, tm) => (op, tm, false))⟩
    -- card `tier5-triage`: a `Val` here is a bit set
    | .Val => some ⟨ix, .Val, bitsetOps t ix.ctx.glob.isNone ++ bitcursOps t⟩   -- card `t6a`: `bitcurs`
    -- card `t6a`
    | .Alias => (aliasOf d ix).map fun _ => ⟨ix, .Alias, aliasOps d ix⟩
    | .Delptr => (delptrOf d ix).map fun _ => ⟨ix, .Delptr,
        [("Access", s!"Delptr.accessDef dp_{t}", false), ("Delete", s!"Delptr.deleteDef dp_{t}", false)]⟩
    | _ => none

/-- The proved field and operation a generated function is, if it is one. -/
def template (ps : List Proved) (f : Ident) : Option (Proved × String × String × Bool) :=
  ps.findSome? (fun pf => (pf.ops.find? (fun (op, _, _) => f == pf.ix.ctx.fn op)).map
    (fun (op, tm, i) => (pf, op, tm, i)))

/-- The sort key and its type of an `Rbtree` field. -/
def sortKey (d : Dmmeta.Db) (ix : Indexed) : CSubset.Ident × ScalarTy :=
  match d.attr? .sortfld ix.ownerName ix.field.name with
  | some (.sortfld ct x) => (Dmmeta.mangle x, (Dmmeta.scalarField d ct x).getD .u64)
  | _ => ("", .u64)

/-- The key and its type of a `Thash` field. -/
def hashKey (d : Dmmeta.Db) (ix : Indexed) : CSubset.Ident × ScalarTy :=
  match d.attr? .thash ix.ownerName ix.field.name with
  | some (.thash ct x _ _) => (Dmmeta.mangle x, (Dmmeta.scalarField d ct x).getD .u64)
  | _ => ("", .u64)

def lookups (pf : Proved) (who : String) : String :=
  String.join (pf.ops.map (fun (op, tm, _) =>
    s!"theorem {tag pf.ix}_lk_{op} : lookupFun program ({who}.fn {op.quote}) = .ok ({tm}) := by rfl\n"))

/-- One `Llist` field's section. -/
def llistSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Llist`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : Llist.Valid ctx_{t} := Llist.valid _\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  for (op, thm, needsValid, lks) in llistSpecs do
    let args := " ".intercalate ((if needsValid then [s!"{t}_valid"] else []) ++ lks.map (fun l => s!"{t}_lk_{l}"))
    out := out ++ s!"/-- `{ix.ctx.fn op}`: `Llist.{thm}` for this field. -/
theorem {t}_{op} : ∀ \{m : Mem} \{o : Path} \{qs : List Path},
    type_of% (Llist.{thm} (c := ctx_{t}) (m := m) (o := o) (qs := qs) (p := program) {args}) :=
  Llist.{thm} {args}

"
  out := out ++ s!"/-- What the list at `o` depends on: `Llist.rep_reads` for this field. -/
theorem {t}_reads (o : Path) (qs : List Path) :
    PReads (Llist.fp ctx_{t} o (· ∈ qs)) (fun m => Llist.Rep ctx_{t} m o qs) :=
  Llist.rep_reads o qs

"
  return out

/-- One `Rbtree` field's section. -/
def rbtreeSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let tr := s!"tr_{t}"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Rbtree`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {tr}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{tr}.c" ++ "\n"
  out := out ++ s!"theorem {t}_names : RbtreeC.TreeNamesOk program {tr} :=\n  Rbtree.treeNamesOk {" ".intercalate (rbtreeTree.map (fun op => s!"{t}_lk_{op}"))}\n\n"
  for (op, thm, as) in rbtreeSpecs do
    let args := " ".intercalate (as.map (fun a =>
      if a == "!V" then s!"{t}_valid" else if a == "!N" then s!"{t}_names" else s!"{t}_lk_{a}"))
    out := out ++ s!"/-- `{ix.ctx.fn op}`: `Rbtree.{thm}` for this field. -/
theorem {t}_{op} : ∀ \{m : Mem} \{o : Path} \{zs : List Path},
    type_of% (Rbtree.{thm} (t := {tr}) (m := m) (o := o) (zs := zs) (p := program) {args}) :=
  Rbtree.{thm} {args}

"
  out := out ++ s!"/-- What the ordered list at `o` depends on: `Rbtree.rep_reads` for this field. -/
theorem {t}_reads (o : Path) (zs : List Path) :
    PReads (Rbtree.repFp {tr} o zs) (fun m => {tr}.Rep m o zs) :=
  Rbtree.rep_reads o zs

"
  return out

/-- One string-keyed `Thash` field's section (card `thash-strkey`): the
general table's theorems (`ThashC.G`) at the string key (`ThashStr`). -/
def thashStrSection (pf : Proved) (k : CSubset.Ident) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let th := s!"th_{t}"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Thash`, string key `{k}`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {th}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{th}.c"
  out := out ++ s!"theorem {t}_lk_span_eq : lookupFun program \"span_eq\" = .ok SpanLib.eqDef := by rfl\n\n"
  let code := s!"(ThashStr.insertCode {t}_lk_Hash {t}_lk_span_eq)"
  let terms : List (String × String × String) :=
    [ ("Hash", "ThashStr.hash_spec", s!"@ThashStr.hash_spec program {th}.c {t}_lk_Hash")
    , ("Find", "ThashStr.find_spec", s!"@ThashStr.find_spec program {th}.c {k.quote} {t}_lk_Find {t}_lk_Hash {t}_lk_span_eq")
    , ("Remove", "ThashC.G.remove_spec", s!"@ThashC.G.remove_spec {th} {t}_valid program {t}_lk_Remove")
    , ("AbsReserve", "ThashC.G.absReserve_spec", s!"@ThashC.G.absReserve_spec {th} {t}_valid program {t}_lk_AbsReserve")
    , ("Reserve", "ThashC.G.reserve_spec",
        s!"@ThashC.G.reserve_spec {th} {t}_valid program {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("AbsReserveMaybe", "ThashC.G.absReserveMaybe_spec",
        s!"@ThashC.G.absReserveMaybe_spec {th} {t}_valid program {t}_lk_AbsReserveMaybe")
    , ("Release", "ThashC.G.release_spec",
        s!"@ThashC.G.release_spec {th} {t}_valid program {t}_lk_Release")
    , ("InsertMaybe", "ThashC.G.insertMaybe_spec",
        s!"@ThashC.G.insertMaybe_spec {th} {t}_valid program _ _ _ {t}_lk_InsertMaybe {code} {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("InsertMaybeReserved", "ThashC.G.insertMaybe_reserved",
        s!"@ThashC.G.insertMaybe_reserved {th} {t}_valid program _ _ _ {t}_lk_InsertMaybe {code} {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("N", "ThashC.G.n_spec", s!"@ThashC.G.n_spec {th} program {t}_lk_N")
    , ("InHashQ", "ThashC.G.inHashQ_spec", s!"@ThashC.G.inHashQ_spec {th} program {t}_lk_InHashQ")
    -- card `thash-rest`
    , ("EmptyQ", "ThashC.G.emptyQ_spec", s!"@ThashC.G.emptyQ_spec {th} program {t}_lk_EmptyQ")
    , ("FindX", "ThashC.G.findX_spec",
        s!"@ThashC.G.findX_spec {th} program _ _ _ _ {t}_lk_FindX {t}_lk_Find (ThashStr.findCode {t}_lk_Hash {t}_lk_span_eq)")
    , ("FindRemove", "ThashC.G.findRemove_spec",
        s!"@ThashC.G.findRemove_spec {th} {t}_valid program _ _ _ _ {t}_lk_FindRemove {t}_lk_Find (ThashStr.findCode {t}_lk_Hash {t}_lk_span_eq) {t}_lk_Remove") ]
  for (op, thm, term) in terms do
    out := out ++ s!"/-- `{ix.ctx.fn (opFun op)}`: `{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- One `unique:N` `Thash` field's section (card `thash-nonunique`): the
general table's theorems (`ThashC.G`) without uniqueness, at the scalar key
(`thg`, `Th.toGU false`) or the string key (`ThashStr`). -/
def thashNuSection (pf : Proved) (sk : Option CSubset.Ident) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let th := s!"th_{t}"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Thash`, unique:N{match sk with | some k => s!", string key `{k}`" | none => ""}) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {th}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{th}.c"
  let (hashT, findCode, hashCode) := match sk with
    | some _ =>
      (s!"@ThashStr.hash_spec program {th}.c {t}_lk_Hash",
       s!"(ThashStr.findCode (u := false) {t}_lk_Hash {t}_lk_span_eq)", s!"(ThashStr.hashCode (u := false) {t}_lk_Hash)")
    | none =>
      (s!"@ThashC.hash_call program thg_{t}.c thg_{t}.kt {t}_lk_Hash",
       s!"(ThashC.Th.findCodeU thg_{t} false {t}_lk_Hash)", s!"(ThashC.Th.hashCodeU thg_{t} false {t}_lk_Hash)")
  if sk.isSome then
    out := out ++ s!"theorem {t}_lk_span_eq : lookupFun program \"span_eq\" = .ok SpanLib.eqDef := by rfl\n"
  out := out ++ "\n"
  let terms : List (String × String × String) :=
    [ ("Hash", if sk.isSome then "ThashStr.hash_spec" else "ThashC.hash_call", hashT)
    , ("Find", "ThashC.G.find_spec_nu", s!"@ThashC.G.find_spec_nu {th} program _ _ _ _ {t}_lk_Find {findCode}")
    , ("Remove", "ThashC.G.remove_spec", s!"@ThashC.G.remove_spec {th} {t}_valid program {t}_lk_Remove")
    , ("AbsReserve", "ThashC.G.absReserve_spec", s!"@ThashC.G.absReserve_spec {th} {t}_valid program {t}_lk_AbsReserve")
    , ("Reserve", "ThashC.G.reserve_spec",
        s!"@ThashC.G.reserve_spec {th} {t}_valid program {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("AbsReserveMaybe", "ThashC.G.absReserveMaybe_spec",
        s!"@ThashC.G.absReserveMaybe_spec {th} {t}_valid program {t}_lk_AbsReserveMaybe")
    , ("Release", "ThashC.G.release_spec",
        s!"@ThashC.G.release_spec {th} {t}_valid program {t}_lk_Release")
    , ("InsertMaybe", "ThashC.G.insertMaybeNu_spec",
        s!"@ThashC.G.insertMaybeNu_spec {th} {t}_valid program _ rfl {t}_lk_InsertMaybe {hashCode} {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("InsertMaybeReserved", "ThashC.G.insertMaybeNu_reserved",
        s!"@ThashC.G.insertMaybeNu_reserved {th} {t}_valid program _ rfl {t}_lk_InsertMaybe {hashCode} {t}_lk_Reserve {t}_lk_AbsReserve")
    , ("N", "ThashC.G.n_spec", s!"@ThashC.G.n_spec {th} program {t}_lk_N")
    , ("InHashQ", "ThashC.G.inHashQ_spec", s!"@ThashC.G.inHashQ_spec {th} program {t}_lk_InHashQ")
    -- card `thash-rest`
    , ("EmptyQ", "ThashC.G.emptyQ_spec", s!"@ThashC.G.emptyQ_spec {th} program {t}_lk_EmptyQ")
    , ("FindX", "ThashC.G.findX_spec", s!"@ThashC.G.findX_spec {th} program _ _ _ _ {t}_lk_FindX {t}_lk_Find {findCode}")
    , ("FindRemove", "ThashC.G.findRemove_spec",
        s!"@ThashC.G.findRemove_spec {th} {t}_valid program _ _ _ _ {t}_lk_FindRemove {t}_lk_Find {findCode} {t}_lk_Remove") ]
  for (op, thm, term) in terms do
    out := out ++ s!"/-- `{ix.ctx.fn (opFun op)}`: `{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- One `Thash` field's section: the chained table's theorems (`ThashC.Th`),
or the open one's (`OhashC.Oh`). -/
def thashSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  if isNuHash d ix then
    return thashNuSection pf (strKeyOf d ix)
  if let some k := strKeyOf d ix then
    return thashStrSection pf k
  let th := if ix.openHash then s!"oh_{t}" else s!"th_{t}"
  let ns := if ix.openHash then "OhashC.Oh" else "ThashC.Th"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Thash`{if ix.openHash then ", open" else ""}) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {th}.Valid := by decide\n\n"
  if ix.openHash then
    out := out ++ s!"theorem {t}_slotApart : {th}.SlotApart := by decide\ntheorem {t}_slotZero : {th}.SlotZero program := rfl\n\n"
  out := out ++ lookups pf s!"{th}.c" ++ "\n"
  out := out ++ s!"/-- `{ix.ctx.fn "Hash"}`: `ThashC.hash_call` for this field. -/
theorem {t}_Hash : type_of% (@ThashC.hash_call program {th}.c {th}.kt {t}_lk_Hash) :=
  @ThashC.hash_call program {th}.c {th}.kt {t}_lk_Hash

"
  let arg (a : String) : String := if a == "!V" then s!"{t}_valid" else if a == "!Z" then s!"{t}_slotZero" else s!"{t}_lk_{a}"
  for (op, thm, as) in (if ix.openHash then ohashSpecs else thashSpecs) do
    let args := " ".intercalate (as.map arg)
    let term := if as.head? == some "!V" then
        s!"@{ns}.{thm} {th} {t}_valid program {" ".intercalate ((as.drop 1).map arg)}"
      else s!"@{ns}.{thm} {th} program {args}"
    out := out ++ s!"/-- `{ix.ctx.fn (opFun op)}`: `{ns}.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  if ix.openHash then
    out := out ++ s!"/-- What the open table at `o` depends on: `OhashC.Oh.rep_frame` for this field. -/
theorem {t}_reads : type_of% (@OhashC.Oh.rep_frame {th}) :=
  @OhashC.Oh.rep_frame {th}

"
  return out

/-- An index's empty representation at owner path `P` (a Lean term), and
the theorem giving it from the owner's zeros (`Amcc/Gen/EmptyProof.lean`). -/
def emptyRep (d : Dmmeta.Db) (j : Indexed) (P : String) : Option (String × String) :=
  let t := tag j
  match j.field.reftype with
  | .Llist => some (s!"Llist.Rep ctx_{t} m ({P}) []", s!"Empty.Llist.rep_zero (c := ctx_{t})")
  | .Ufind => some (s!"Ufind.Rep ctx_{t} m ({P}) []", s!"Empty.Ufind.rep_zero (c := ctx_{t})")
  | .Rbtree => some (s!"tr_{t}.Rep m ({P}) []", s!"Empty.Tr.rep_zero (t := tr_{t})")
  | .Thash =>
    if j.openHash then some (s!"oh_{t}.Rep m ({P}) []", s!"Empty.Oh.rep_zero (t := oh_{t})")
    else if isGHash d j then some (s!"th_{t}.Rep m ({P}) []", s!"Empty.G.rep_zero (t := th_{t})")
    else some (s!"th_{t}.Rep m ({P}) []", s!"Empty.Th.rep_zero (t := th_{t})")
  | .Bheap => some (s!"bh_{t}.Rep m ({P}) []", s!"Empty.Bh.rep_zero (t := bh_{t})")
  | .Tary => some (s!"Tary.RepB ctx_{t} structs m ({P}) none 0 []", s!"Empty.Tary.rep_zero (c := ctx_{t})")
  -- card `ptrary`: the owner fields are `Tary`'s
  | .Ptrary =>
    -- card `ptrary-rest`: heap-like
    if d.ptraryHeap j.ownerName j.field.name then some (s!"ph_{t}.Rep m ({P}) []", s!"PtraryC.Ph.rep_zero (t := ph_{t})")
    else some (s!"pa_{t}.Rep m ({P}) []", s!"PtraryC.Pa.rep_zero (t := pa_{t})")
  | _ => none

/-- The owner fields an index's emptiness reads, with their zeros. -/
def emptyZs (d : Dmmeta.Db) (j : Indexed) : String :=
  let t := tag j
  match j.field.reftype with
  | .Llist => s!"Empty.llistZ ctx_{t}" | .Ufind => s!"Empty.ufindZ ctx_{t}" | .Rbtree => s!"Empty.rbtreeZ tr_{t}"
  | .Thash => if j.openHash then s!"Empty.ohashZ oh_{t}" else if isGHash d j then s!"Empty.thashGZ th_{t}"
      else s!"Empty.thashZ th_{t}"
  | .Bheap => s!"Empty.bheapZ bh_{t}"
  | _ => s!"Empty.taryZ ctx_{t}"

/-- A pool's new row: every index it owns, and every index inside its
`Inlary` elements, is empty (`Empty.cleared_zeroOn`). -/
def newRowEmpty (d : Dmmeta.Db) (ixs : List Indexed) (ix : Indexed) : String := Id.run do
  let t := tag ix
  let E := ix.ctx.elem
  let mut out := ""
  for j in ixs.filter (fun j => j.ctx.owner == E && j.ctx.glob.isNone) do
    match emptyRep d j "pathApp (Tpool.rowP b) []" with
    | some (rep, thm) =>
      out := out ++ s!"/-- A new `{E}` row holds `{j.ownerName}.{j.field.name}` empty. -/
theorem {t}_new_{tag j} \{m : Mem} \{b : Nat} (hcl : Tpool.Cleared ctx_{t} structs m b) :
    {rep} :=
  {thm} (Empty.cleared_zeroOn hcl (by decide))

"
    | none => pure ()
  for k in ixs.filter (fun k => k.ctx.owner == E && k.field.reftype == .Inlary && k.ctx.glob.isNone) do
    let n := (inlaryBound d k).getD 0
    for j in ixs.filter (fun j => j.ctx.owner == k.ctx.elem) do
      match emptyRep d j s!"Inlary.elemP (Tpool.rowP b) ctx_{tag k}.fld i" with
      | some (rep, thm) =>
        out := out ++ s!"/-- A new `{E}` row holds `{j.ownerName}.{j.field.name}` empty in every element of `{k.ownerName}.{k.field.name}`. -/
theorem {t}_new_{tag k}_{tag j} \{m : Mem} \{b : Nat} (hcl : Tpool.Cleared ctx_{t} structs m b) (i : Nat) (hi : i < {n}) :
    {rep} :=
  {thm} (Empty.cleared_zeroOn hcl ((show ∀ i, i < {n} →
    Empty.ZeroLeaves structs ctx_{t}.elem [.fld ctx_{tag k}.fld, .idx i] ({emptyZs d j}) by decide) i hi))

"
      | none => pure ()
  return out

/-- One `Tpool` field's section. -/
def tpoolSection (d : Dmmeta.Db) (ixs : List Indexed) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let unx : Option String := if xrefs.any (fun q => q.1 == ix.ctx.elem) then some s!"{ix.ctx.elem}_Unxref" else none
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Tpool`) -/\n\n"
  out := out ++ s!"theorem {t}_zok : Tpool.ZOk ctx_{t} structs program := by decide\n"
  out := out ++ s!"theorem {t}_nextIn : Tpool.NextIn ctx_{t} structs := by decide\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  let arg (a : String) : String :=
    if a == "!Z" then s!"{t}_zok" else if a == "!N" then s!"{t}_nextIn" else if a == "!S" then "structs"
    else if a.startsWith "\"" then a else s!"{t}_lk_{a}"
  let specs := tpoolSpecs ++ (match unx with
    | some u => [("Delete", "delete_after", ["!S", u.quote, "Delete", "!Z", "!N"])]
    | none => [("Delete", "delete_spec", ["!S", "Delete", "!Z", "!N"])])
  for (nm, thm, as) in specs do
    let term := if as.head? == some "!S" then
        s!"@Tpool.{thm} ctx_{t} structs program {" ".intercalate ((as.drop 1).map arg)}"
      else s!"@Tpool.{thm} ctx_{t} program {" ".intercalate (as.map arg)}"
    out := out ++ s!"/-- `{ix.ctx.fn (nm.splitOn "_").head!}`: `Tpool.{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  out := out ++ newRowEmpty d ixs ix
  return out

/-- One `Bheap` field's section. -/
def bheapSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let bh := s!"bh_{t}"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Bheap`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {bh}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{bh}.c" ++ "\n"
  for (op, thm, as) in bheapSpecs do
    let lks := " ".intercalate ((as.filter (· != "!V")).map (fun a => s!"{t}_lk_{a}"))
    let term := if as.head? == some "!V" then s!"@BheapC.Bh.{thm} {bh} {t}_valid program {lks}"
      else s!"@BheapC.Bh.{thm} {bh} program {lks}"
    out := out ++ s!"/-- `{ix.ctx.fn (opFun op)}`: `BheapC.Bh.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- What the heap at `o` depends on: `BheapC.Bh.rep_frame` for this field. -/
theorem {t}_reads : type_of% (@BheapC.Bh.rep_frame {bh}) :=
  @BheapC.Bh.rep_frame {bh}

"
  return out

/-- One `Ptr` field's section. -/
def ptrSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Ptr`) -/\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  for (op, thm, lk) in [("Get", "get_spec", "Get"), ("Set", "set_spec", "Set"), ("GetSet", "get_set", "Get")] do
    let term := s!"@Ptr.{thm} ctx_{t} program {t}_lk_{lk}"
    out := out ++ s!"/-- `{ix.ctx.fn lk}`: `Ptr.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- `{ix.ctx.fn "Set"}` writes the field alone: `Ptr.set_writes` for this field. -/
theorem {t}_SetWrites : type_of% (@Ptr.set_writes ctx_{t}) :=
  @Ptr.set_writes ctx_{t}

"
  return out

/-! ### card `tier3-small`: a `Ptr` under an xref -/

/-- A `Ptr` index's `Valid`, by `decide`, and `InsertMaybe`'s and `Remove`'s
cases (`Ptr.insertMaybe_ok`, …) for this field. -/
def ptrIxSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"theorem {t}_valid : Ptr.Valid ctx_{t} := by decide\n\n"
  for (op, thm, lk, v) in [("InsertMaybeOk", "insertMaybe_ok", "InsertMaybe", true),
      ("InsertMaybeFull", "insertMaybe_full", "InsertMaybe", false), ("RemoveHit", "remove_hit", "Remove", true),
      ("RemoveMiss", "remove_miss", "Remove", false)] do
    let term := s!"@Ptr.{thm} ctx_{t} program{if v then s!" {t}_valid" else ""} {t}_lk_{lk}"
    out := out ++ s!"/-- `{ix.ctx.fn lk}`: `Ptr.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-! ### card `tier3-small`: a `Bitfld` -/

/-- One `Bitfld` field's section: `Valid` by `decide`, the lookups, and
`Bitfld.get_spec`, `set_spec`, `get_set`, `set_writes` for this field. -/
def bitfldSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Bitfld`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : Bitfld.Bf.Valid bf_{t} := by decide\n\n"
  out := out ++ lookups pf s!"bf_{t}.c" ++ "\n"
  for (op, thm, lk) in [("Get", "get_spec", "Get"), ("Set", "set_spec", "Set"), ("GetSet", "get_set", "Get")] do
    let term := s!"@Bitfld.{thm} bf_{t} program {t}_valid {t}_lk_{lk}"
    out := out ++ s!"/-- `{ix.ctx.fn lk}`: `Bitfld.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- `{ix.ctx.fn "Set"}` writes the source field alone: `Bitfld.set_writes` for this field. -/
theorem {t}_SetWrites : type_of% (@Bitfld.set_writes bf_{t}) :=
  @Bitfld.set_writes bf_{t}

"
  return out

/-! ### card `t6a`: an alias's section -/

/-! ### card `t6a`: a bit set's `bitcurs` -/

/-- The cursor's call specifications (the lookups are the bit set's). -/
def bitcursSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := ""
  for (op, thm, v) in [("Reset", "reset_spec", true), ("ValidQ", "validQ_spec", true), ("Access", "access_spec", false),
      ("Next", "next_spec", true)] do
    let term := s!"@Bitcurs.{thm} bs_{t} program{if v then s!" {t}_valid" else ""} {t}_lk_bitcurs_{op}"
    out := out ++ s!"/-- `{ix.ctx.fn s!"bitcurs_{op}"}`: `Bitcurs.{thm}` for this field. -/
theorem {t}_bitcurs_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- One alias's section: the lookups, `Get`, `Set`, `Get` after `Set`, the
footprint, and the reader. -/
def aliasSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Alias`) -/\n\n"
  out := out ++ lookups pf s!"al_{t}.c" ++ "\n"
  let rd := if aliasReads d ix then [("ReadStrptrMaybe", "readStrptrMaybe_spec", "ReadStrptrMaybe")] else []
  for (op, thm, lk) in [("Get", "get_spec", "Get"), ("Set", "set_spec", "Set"), ("GetSet", "get_set", "Get")] ++ rd do
    let term := s!"@Alias.{thm} al_{t} program {t}_lk_{lk}"
    out := out ++ s!"/-- `{ix.ctx.fn lk}`: `Alias.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- `{ix.ctx.fn "Set"}` writes the source field alone: `Alias.set_writes` for this field. -/
theorem {t}_SetWrites : type_of% (@Alias.set_writes al_{t}) :=
  @Alias.set_writes al_{t}

"
  return out

/-- card `t6a`: one `Delptr`'s section: the lookups and `Access`, `Delete`
in each case. -/
def delptrSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Delptr`) -/\n\n"
  out := out ++ lookups pf s!"dp_{t}.c" ++ "\n"
  for (op, thm, lk) in [("AccessSome", "access_some", "Access"), ("AccessNew", "access_new", "Access"),
      ("AccessRefused", "access_refused", "Access"), ("DeleteNone", "delete_none", "Delete"),
      ("DeleteSome", "delete_some", "Delete")] do
    let term := s!"@Delptr.{thm} dp_{t} program {t}_lk_{lk}"
    out := out ++ s!"/-- `{ix.ctx.fn lk}`: `Delptr.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- card `t6a`: a ctype's `Init` section: `Valid` by `decide`, the lookup,
`Init.init_spec`, `reads`, `writes`. -/
def initSection (q : Init.In) : String :=
  let c := q.c.owner
  s!"/-! ## `{c}_Init`: the ctype's defaults -/

theorem ini_{c}_valid : Init.In.Valid ini_{c} := by decide

theorem ini_{c}_lk : lookupFun program ini_{c}.name = .ok (Init.initDef ini_{c}) := by rfl

/-- `{c}_Init`: `Init.init_spec` for this ctype. -/
theorem {c}_Init : type_of% (@Init.init_spec ini_{c} program ini_{c}_valid ini_{c}_lk) :=
  @Init.init_spec ini_{c} program ini_{c}_valid ini_{c}_lk

/-- After `{c}_Init` each default is read back: `Init.reads` for this ctype. -/
theorem {c}_InitReads : type_of% (@Init.reads ini_{c} ini_{c}_valid) :=
  @Init.reads ini_{c} ini_{c}_valid

/-- `{c}_Init` writes the defaults' fields alone: `Init.writes` for this ctype. -/
theorem {c}_InitWrites : type_of% (@Init.writes ini_{c}) :=
  @Init.writes ini_{c}

"

/-! ### card `tier4`: a `Charset` -/

/-- One `Charset` field's section: the runs its expression names (by
`decide`, from `Dmmeta.charsetRuns`), their bounds, the lookup, and
`Charset.match_spec` for this field. -/
def charsetSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Charset`) -/\n\n"
  if let some (e, r, _) := charsetOf d ix then
    out := out ++ s!"/-- The runs are what the expression names. -/
theorem {t}_runs : Dmmeta.charsetRuns {e.quote}.toList {r} = some cs_{t} := by decide

"
  out := out ++ s!"theorem {t}_fits : Charset.Fits cs_{t} := by decide\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  let term := s!"@Charset.match_spec ctx_{t} cs_{t} program {t}_lk_Match {t}_fits"
  out := out ++ s!"/-- `{ix.ctx.fn "Match"}`: `Charset.match_spec` for this field. -/
theorem {t}_Match : type_of% ({term}) :=
  {term}

"
  return out

/-! ### card `tier5-triage`: a single-word `Bitset`, and `Pmask` -/

/-- A bit set's call specifications: the operation, the theorem, whether it
takes `Valid` (`OrBits`/`ClearBits` off the root only). -/
def bitsetSpecs (offRoot : Bool) : List (String × String × Bool) :=
  [ ("N", "n_spec", false), ("Nbits", "nbits_spec", false), ("qGetBit", "qGetBit_spec", true)
  , ("GetBit", "getBit_spec", true), ("qSetBit", "qSetBit_spec", true), ("SetBit", "setBit_spec", true)
  , ("qClearBit", "qClearBit_spec", true), ("ClearBit", "clearBit_spec", true)
  , ("qSetBitVal", "qSetBitVal_spec", true), ("qOrBitVal", "qOrBitVal_spec", true)
  , ("BitsEmptyQ", "bitsEmptyQ_spec", true), ("ClearBitsAll", "clearBitsAll_spec", true) ]
  ++ (if offRoot then [("OrBits", "orBits_spec", true), ("ClearBits", "clearBits_spec", true)] else [])
  ++ [("Sum1s", "sum1s_spec", true), ("Sup", "sup_spec", true)]

/-- The members of a presence mask (none for a plain bit set). -/
def pmaskMembersOf (d : Dmmeta.Db) (ix : Indexed) : List Pmask.Pm := ((bitsetOf d ix).map (·.2)).getD []

/-- A presence mask's member functions, for the list of what is covered. -/
def pmaskFns (d : Dmmeta.Db) (pf : Proved) : List Ident :=
  if pf.rt != .Val then [] else
  (pmaskMembersOf d pf.ix).flatMap (fun q =>
    [q.c.fn (q.nm ++ "Q"), q.c.fn ("Set" ++ q.nm), q.c.fn (q.nm ++ "_GetBit")])

/-- One bit set's section: `Valid` by `decide`, the lookups, a call
specification per function, `word_writes`; then, for a presence mask, each
member's `Valid`, lookups and three call specifications. -/
def bitsetSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Bitset`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : Bitset.Bs.Valid bs_{t} := by decide\n\n"
  out := out ++ lookups pf s!"bs_{t}.c" ++ "\n"
  for (op, thm, v) in bitsetSpecs ix.ctx.glob.isNone do
    let term := s!"@Bitset.{thm} bs_{t} program{if v then s!" {t}_valid" else ""} {t}_lk_{op}"
    out := out ++ s!"/-- `{ix.ctx.fn op}`: `Bitset.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- The word's writers write the word alone: `Bitset.word_writes` for this field. -/
theorem {t}_writes : type_of% (@Bitset.word_writes bs_{t}) :=
  @Bitset.word_writes bs_{t}

"
  for (q, k) in (pmaskMembersOf d ix).zipIdx do
    let mq := s!"pm_{t}_{k}"
    out := out ++ s!"/-! ### `{ix.ownerName}.{ix.field.name}`: member `{q.m}`, bit {q.bit} -/\n\n"
    out := out ++ s!"theorem {mq}_valid : Pmask.Pm.Valid {mq} := by decide\n\n"
    for (op, nmE, dn, thm, v) in [(q.nm ++ "Q", s!"{mq}.nm ++ \"Q\"", "presentQDef", "presentQ_spec", true),
        ("Set" ++ q.nm, s!"\"Set\" ++ {mq}.nm", "setPresentDef", "setPresent_spec", true),
        (q.nm ++ "_GetBit", s!"{mq}.nm ++ \"_GetBit\"", "getBitDef", "getBit_spec", false)] do
      out := out ++ s!"theorem {mq}_lk_{op} : lookupFun program ({mq}.c.fn ({nmE})) = .ok (Pmask.{dn} {mq}) := by rfl\n\n"
      let term := s!"@Pmask.{thm} {mq} program{if v then s!" {mq}_valid" else ""} {mq}_lk_{op}"
      out := out ++ s!"/-- `{q.c.fn op}`: `Pmask.{thm}` for this member. -/
theorem {mq}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- `Tary`'s call specifications: the name, the theorem, and its arguments
after the field (`!Z`: `ZOk`, else a lookup). -/
def tarySpecs : List (String × String × List String) :=
  [ ("N", "n_spec", ["N"]), ("Find", "find_spec", ["Find"]), ("qFind", "qFind_spec", ["qFind"])
  , ("RemoveAll", "removeAll_spec", ["RemoveAll"]), ("Release", "release_spec", ["Release"])
  , ("AbsReserve", "absReserve_spec", ["AbsReserve", "!Z"])
  , ("Reserve", "reserve_spec", ["Reserve", "AbsReserve", "!Z"])
  , ("AbsReserveMaybe", "absReserveMaybe_spec", ["AbsReserveMaybe", "!Z"])
  , ("Alloc", "alloc_spec", ["Alloc", "Reserve", "AbsReserve", "!Z"])
  , ("AllocRoom", "alloc_room", ["Alloc", "Reserve", "AbsReserve", "!Z"]) ]

/-- Card `tary-rest`'s call specifications, as `tarySpecs` (`!G`: the field is
row-owned, by `rfl`); `Setary`'s for a row-owned field only. -/
def taryRestSpecs (rowOwned : Bool) : List (String × String × List String) :=
  [ ("EmptyQ", "emptyQ_spec", ["EmptyQ"]), ("Max", "max_spec", ["Max"]), ("Last", "last_spec", ["Last", "Find"])
  , ("qLast", "qLast_spec", ["qLast", "qFind"]), ("RemoveLast", "removeLast_spec", ["RemoveLast"])
  , ("Remove", "remove_spec", ["Remove", "!Z"])
  , ("AllocN", "allocN_spec", ["AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"])
  , ("AllocNVal", "allocNVal_spec", ["AllocNVal", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"])
  , ("AllocNAt", "allocNAt_spec", ["AllocNAt", "AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"])
  , ("AllocAt", "allocAt_spec", ["AllocAt", "AllocNAt", "AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"]) ]
  ++ (if rowOwned then
    [ ("Setary", "setary_spec", ["!G", "Setary", "RemoveAll", "Alloc", "Reserve", "AbsReserve", "!Z"])
    , ("SetarySelf", "setary_self", ["!G", "Setary", "RemoveAll", "Reserve", "AbsReserve", "!Z"]) ]
  else [])

/-- card `tier3-last`: the element-span functions' call specifications
(`Gen/TarySpan.lean`), as `tarySpecs`. -/
def tarySpanSpecs (rowOwned : Bool) : List (String × String × List String) :=
  [ ("Getary", "getary_spec", ["Getary"]), ("AddaryAlias", "addary_alias", ["Addary"])
  , ("Addary", "addary_spec", ["Addary", "AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"])
  , ("InsaryAlias", "insary_alias", ["Insary"])
  , ("Insary", "insary_spec", ["Insary", "AllocNAt", "AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"]) ]
  ++ (if rowOwned then
    [ ("Setary2Alias", "setary2_alias", ["!G", "Setary2", "RemoveAll", "Addary"])
    , ("Setary2", "setary2_spec",
        ["!G", "Setary2", "RemoveAll", "Addary", "AllocN", "Alloc", "Reserve", "AbsReserve", "Find", "!Z"]) ]
  else [])

/-- One `Tary` field's section. -/
def tarySection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Tary`) -/\n\n"
  out := out ++ s!"theorem {t}_zok : Tpool.ZOk ctx_{t} structs program := by decide\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  for (nm, thm, as) in tarySpecs ++ taryRestSpecs ix.ctx.glob.isNone
      ++ tarySpanSpecs ix.ctx.glob.isNone do   -- card `tier3-last`
    let args := " ".intercalate (as.map (fun a =>
      if a == "!Z" then s!"{t}_zok" else if a == "!G" then "rfl" else s!"{t}_lk_{a}"))
    let term := s!"@Tary.{thm} ctx_{t} structs program {args}"
    out := out ++ s!"/-- `{ix.ctx.fn (opFun nm)}`: `Tary.{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- What the array at `o` depends on: `Tary.rep_reads` for this field. -/
theorem {t}_reads : type_of% (@Tary.rep_reads ctx_{t} structs) :=
  @Tary.rep_reads ctx_{t} structs

/-- A leaf of row `i` written through `{ix.ctx.fn "Find"}`'s pointer: `Tary.wrP_row` for this field. -/
theorem {t}_WriteRow : type_of% (@Tary.wrP_row ctx_{t} structs program {t}_zok) :=
  @Tary.wrP_row ctx_{t} structs program {t}_zok

"
  return out

/-! ### `Ptrary` (card `ptrary`) -/

/-- `Ptrary`'s call specifications for uniqueness `u`: the name, the theorem
(in `PtraryC.Pa`), and its arguments after the field (`!V`: `Valid`, `!U`:
the uniqueness, by `rfl`; else a lookup). -/
def ptrarySpecs (u : Bool) : List (String × String × List String) :=
  [ ("Reserve", "reserve_spec", ["!V", "Reserve"]), ("Insert", "insert_spec", ["!V", "Insert", "Reserve"])
  , ("InsertReserved", "insert_reserved", ["!V", "Insert", "Reserve"])
  , ("Remove", "remove_spec", ["!V", "Remove"]), ("RemoveAll", "removeAll_spec", ["!V", "RemoveAll"])
  , ("Find", "find_spec", ["Find"]), ("qFind", "qFind_spec", ["qFind"]), ("qLast", "qLast_spec", ["qLast"])
  , ("N", "n_spec", ["N"]), ("EmptyQ", "emptyQ_spec", ["EmptyQ"]) ]
  ++ (if u then
    [ ("InsertIn", "insert_in", ["Insert", "!U"]), ("RemoveErase", "remove_erase", ["!V", "Remove", "!U"])
    , ("RemoveOut", "remove_out", ["Remove", "!U"])
    , ("InsertMaybe", "insertMaybe_spec", ["!V", "InsertMaybe", "Insert", "Reserve", "!U"])
    , ("InsertMaybeIn", "insertMaybe_in", ["InsertMaybe", "Insert", "!U"]), ("InAryQ", "inAryQ_spec", ["InAryQ"]) ]
  else
    [ ("ScanInsertMaybe", "scanInsertMaybe_spec", ["!V", "ScanInsertMaybe", "Insert", "Reserve", "!U"])
    , ("ScanInsertMaybeIn", "scanInsertMaybe_in", ["ScanInsertMaybe"]) ])

/-- The function a `Ptrary` specification is about. -/
def ptraryFun : String → String
  | "InsertReserved" | "InsertIn" => "Insert"
  | "RemoveErase" | "RemoveOut" => "Remove"
  | "InsertMaybeIn" => "InsertMaybe"
  | "ScanInsertMaybeIn" => "ScanInsertMaybe"
  | op => op

/-- One `Ptrary` field's section. -/
def ptrarySection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let pa := s!"pa_{t}"
  let u := d.ptraryUnique ix.ownerName ix.field.name
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Ptrary`, unique:{if u then "Y" else "N"}) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {pa}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{pa}.c" ++ "\n"
  for (op, thm, as) in ptrarySpecs u do
    let args := " ".intercalate (as.map (fun a =>
      if a == "!V" then s!"{t}_valid" else if a == "!U" then "rfl" else s!"{t}_lk_{a}"))
    let term := if as.head? == some "!V" then
        s!"@PtraryC.Pa.{thm} {pa} {t}_valid program {" ".intercalate ((args.splitOn " ").drop 1)}"
      else s!"@PtraryC.Pa.{thm} {pa} program {args}"
    out := out ++ s!"/-- `{ix.ctx.fn (ptraryFun op)}`: `PtraryC.Pa.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- What the array at `o` depends on: `PtraryC.Pa.rep_frame` for this field. -/
theorem {t}_reads : type_of% (@PtraryC.Pa.rep_frame {pa}) :=
  @PtraryC.Pa.rep_frame {pa}

"
  -- card `t5c`: the sort functions, for every key `κ` of the rows
  if let some so := sortOfIx d ix then
    let so' := s!"so_{t}"
    let specs : List (String × String × Bool × String) :=
      [ ("Swap", "swap_spec", false, s!"{u}"), ("Rotleft", "rotleft_spec", false, s!"{u}")
      , ("Lt", "lt_spec", false, ""), ("SortedQ", "sortedQ_spec", true, s!"{u}") ]
      ++ (if Sort.needIns so then [("IntInsertionSort", "intInsertionSort_spec", true, ""),
            ("InsertionSort", "sort_spec", true, s!"{u} \"InsertionSort\"")] else [])
      ++ (if Sort.needHeap so then [("HeapSort", "sort_spec", true, s!"{u} \"HeapSort\"")] else [])
      ++ (if Sort.needQuick so then [("QuickSort", "sort_spec", true, s!"{u} \"QuickSort\"")] else [])
    for (op, thm, k, rest) in specs do
      let term := s!"@Sort.{thm} {so'}{if k then " κ" else ""} program{if rest.isEmpty then "" else " " ++ rest} {t}_lk_{op}"
      out := out ++ (if k then s!"/-- `{ix.ctx.fn op}`: `Sort.{thm}` for this field, for every key `κ`. -/
theorem {t}_{op} : ∀ (κ : Path → Nat), type_of% ({term}) :=
  fun κ => {term}

" else s!"/-- `{ix.ctx.fn op}`: `Sort.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

")
  return out

/-! ### A heap-like `Ptrary` (card `ptrary-rest`) -/

/-- A heap-like `Ptrary`'s call specifications: the name, the namespace
(`Ph`, or `Pa` for `unique:Y`'s readers, at `ph.pa`), the theorem, and its
arguments after the field (`!V`: `Valid`; else a lookup). -/
def ptraryHSpecs : List (String × String × String × List String) :=
  [ ("Reserve", "Ph", "reserve_spec", ["!V", "Reserve"]), ("Insert", "Ph", "insert_spec", ["!V", "Insert", "Reserve"])
  , ("InsertIn", "Ph", "insert_in", ["Insert"])
  , ("InsertMaybe", "Ph", "insertMaybe_spec", ["!V", "InsertMaybe", "Insert", "Reserve"])
  , ("InsertMaybeIn", "Ph", "insertMaybe_in", ["InsertMaybe", "Insert"])
  , ("Remove", "Ph", "remove_spec", ["!V", "Remove"]), ("RemoveOut", "Ph", "remove_out", ["Remove"])
  , ("RemoveAll", "Ph", "removeAll_spec", ["!V", "RemoveAll"])
  , ("First", "Ph", "first_spec", ["First"]), ("Last", "Ph", "last_spec", ["Last"])
  , ("RemoveFirst", "Ph", "removeFirst_spec", ["!V", "RemoveFirst", "First", "Remove"])
  , ("RemoveLast", "Ph", "removeLast_spec", ["!V", "RemoveLast", "Last", "Remove"])
  , ("Find", "Pa", "find_spec", ["Find"]), ("qFind", "Pa", "qFind_spec", ["qFind"]), ("qLast", "Pa", "qLast_spec", ["qLast"])
  , ("N", "Pa", "n_spec", ["N"]), ("EmptyQ", "Pa", "emptyQ_spec", ["EmptyQ"]), ("InAryQ", "Pa", "inAryQ_spec", ["InAryQ"]) ]

/-- One heap-like `Ptrary` field's section. -/
def ptraryHSection (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let ph := s!"ph_{t}"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Ptrary`, heaplike:Y) -/\n\n"
  out := out ++ s!"theorem {t}_valid : {ph}.Valid := by decide\n\n"
  out := out ++ lookups pf s!"{ph}.c" ++ "\n"
  for (op, ns, thm, as) in ptraryHSpecs do
    let lks := " ".intercalate ((as.filter (· != "!V")).map (fun a => s!"{t}_lk_{a}"))
    let who := if ns == "Pa" then s!"{ph}.pa" else ph
    let term := if as.head? == some "!V" then s!"@PtraryC.{ns}.{thm} {who} {t}_valid program {lks}"
      else s!"@PtraryC.{ns}.{thm} {who} program {lks}"
    let fn := match op with
      | "InsertIn" => "Insert" | "InsertMaybeIn" => "InsertMaybe" | "RemoveOut" => "Remove" | o => o
    out := out ++ s!"/-- `{ix.ctx.fn fn}`: `PtraryC.{ns}.{thm}` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- What the array at `o` depends on: `PtraryC.Ph.rep_frame` for this field. -/
theorem {t}_reads : type_of% (@PtraryC.Ph.rep_frame {ph}) :=
  @PtraryC.Ph.rep_frame {ph}

"
  return out

/-- `Lary`'s call specifications (card `lary`): the name, the function, the
theorem, and its arguments after the field (`!Z`: `ZOk`, `!U`: the
element's `Unxref`, else a lookup); the removals by whether the element has
xrefs. -/
def larySpecs (xr : Bool) : List (String × String × String × List String) :=
  [ ("N", "N", "n_spec", ["N"]), ("EmptyQ", "EmptyQ", "emptyQ_spec", ["EmptyQ"])
  , ("qFind", "qFind", "qFind_spec", ["qFind"]), ("Find", "Find", "find_spec", ["Find", "qFind"])
  , ("Last", "Last", "last_spec", ["Last", "Find", "qFind"])
  , ("AllocMem", "AllocMem", "allocMem_spec", ["AllocMem", "!Z"])
  , ("AllocMaybe", "AllocMaybe", "allocMaybe_spec", ["AllocMaybe", "AllocMem", "!Z"])
  , ("Alloc", "Alloc", "alloc_spec", ["Alloc", "AllocMaybe", "AllocMem", "!Z"]) ] ++
  (if xr then
    [ ("RemoveLast", "RemoveLast", "removeLast_after", ["!U", "RemoveLast", "qFind"])
    , ("RemoveLastEmpty", "RemoveLast", "removeLast_empty", ["!U", "RemoveLast"])
    , ("RemoveAll", "RemoveAll", "removeAll_after", ["!U", "RemoveAll", "RemoveLast", "qFind"]) ]
  else
    [ ("RemoveLast", "RemoveLast", "removeLast_spec", ["RemoveLast"])
    , ("RemoveAll", "RemoveAll", "removeAll_spec", ["RemoveAll"]) ])

/-- One `Lary` field's section (card `lary`). -/
def larySection (d : Dmmeta.Db) (ixs : List Indexed) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let xr := xrefs.any (fun q => q.1 == ix.ctx.elem)
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Lary`) -/\n\n"
  out := out ++ s!"theorem {t}_zok : Tpool.ZOk ctx_{t} structs program := by decide\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  for (nm, f, thm, as) in larySpecs xr do
    let args := " ".intercalate (as.map (fun a =>
      if a == "!Z" then s!"{t}_zok" else if a == "!U" then s!"{ix.ctx.elem}_Unxref".quote else s!"{t}_lk_{a}"))
    let term := s!"@Lary.{thm} ctx_{t} structs program {args}"
    out := out ++ s!"/-- `{ix.ctx.fn f}`: `Lary.{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- What the level array at `o` depends on: `Lary.rep_reads` for this field. -/
theorem {t}_reads : type_of% (@Lary.rep_reads ctx_{t} structs) :=
  @Lary.rep_reads ctx_{t} structs

"
  return out

/-- The reftypes whose `IxSpec` exists (`Amcc/Gen/XrefIx.lean`), with the
call depth their insert and remove need. -/
def ixDepth : Dmmeta.Reftype → Option Nat
  | .Llist => some 0
  | .Rbtree => some 4
  | .Thash => some 2
  | .Bheap => some 1
  | .Ptrary => some 1   -- card `ptrary-rest`: `Insert` calls `Reserve`
  | .Ptr => some 0   -- card `tier3-small`
  | _ => none

/-- An index has an `IxSpec`: a list, a tree, a hash (an open one is unique;
a chained one any key, either uniqueness: card `thash-g-ixspec`). -/
def ixCovered (x : XrefIx) : Bool :=
  (ixDepth x.ix.field.reftype).isSome && (x.ix.field.reftype != .Thash || x.uniq.isSome || !x.ix.openHash)

/-- An element is covered when every one of its indexes has an `IxSpec`. -/
def xrefCovered (xs : List XrefIx) : Bool := xs.all ixCovered

/-- An index's `IxSpec`, as a term over the field's facts in its `Spec`
module; `key` names the sort-key function an `Rbtree`'s takes. -/
def ixSpecTerm (d : Dmmeta.Db) (ix : Indexed) (key : String) : String :=
  let t := s!"{ix.ctx.owner}_{ix.ctx.fld}"
  -- card `thash-g-ixspec`: a `ThashC.G` hash (a string key, or `unique:N`)
  let gTerm : Option String :=
    if !isGHash d ix then none
    else if isNuHash d ix then
      let hashCode := match strKeyOf d ix with
        | some _ => s!"(ThashStr.hashCode (u := false) {t}_lk_Hash)"
        | none => s!"(ThashC.Th.hashCodeU thg_{t} false {t}_lk_Hash)"
      some s!"Xref.thashNuIx th_{t} program {t}_valid rfl {t}_lk_InsertMaybe {hashCode} {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Remove"
    else
      let k := (strKeyOf d ix).getD ""
      some (s!"Xref.thashGIx th_{t} program {t}_valid rfl {t}_lk_InsertMaybe (ThashStr.insertCode {t}_lk_Hash {t}_lk_span_eq) " ++
        s!"{t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find (ThashStr.findCode {t}_lk_Hash {t}_lk_span_eq) {t}_lk_Remove " ++
        s!"{k.quote} true (fun h => ThashStr.keyArg_ka (key := {k.quote}) h)")
  if let some g := gTerm then g else
  if ix.field.reftype == .Rbtree then
    s!"Xref.rbtreeIx tr_{t} program {key} {t}_valid {t}_names {t}_lk_InsertImpl {t}_lk_Insert {t}_lk_RemoveImpl {t}_lk_Remove"
  else if ix.field.reftype == .Bheap then
    s!"Xref.bheapIx bh_{t} program {t}_valid {t}_lk_Insert {t}_lk_Reserve {t}_lk_Upheap {t}_lk_Downheap {t}_lk_Remove"
  else if ix.field.reftype == .Thash && ix.openHash then
    s!"Xref.ohashIx oh_{t} program {t}_valid {t}_slotApart {t}_slotZero {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find {t}_lk_Remove"
  else if ix.field.reftype == .Thash then
    s!"Xref.thashIx th_{t} program {t}_valid {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find {t}_lk_Remove"
  -- card `ptrary-rest`: a `unique:Y` array (an xref over a `unique:N` one is rejected)
  else if isHeapPtrary d ix then
    s!"Xref.ptraryHIx ph_{t} program {t}_valid {t}_lk_Insert {t}_lk_Reserve {t}_lk_Remove"
  else if ix.field.reftype == .Ptrary then
    s!"Xref.ptraryIx pa_{t} program {t}_valid rfl {t}_lk_Insert {t}_lk_Reserve {t}_lk_Remove"
  -- card `tier3-small`
  else if ix.field.reftype == .Ptr then
    s!"Xref.ptrIx ctx_{t} program {t}_valid {t}_lk_InsertMaybe {t}_lk_Remove {t}_lk_Get"   -- card `t5a`: `Get`
  else s!"Xref.llistIx ctx_{t} program {t}_valid {t}_lk_Insert {t}_lk_Remove"

/-- The field context term of an index's `IxSpec`. -/
def ixCtxTerm (ix : Indexed) : String :=
  let t := s!"{ix.ctx.owner}_{ix.ctx.fld}"
  if ix.field.reftype == .Rbtree then s!"tr_{t}.c"
  else if ix.field.reftype == .Bheap then s!"bh_{t}.c"
  else if ix.field.reftype == .Thash then (if ix.openHash then s!"oh_{t}.c" else s!"th_{t}.c")
  else s!"ctx_{t}"

/-- An index with an `IxSpec`, outside an xref: a list, a tree, a heap, or a hash (scalar or string-keyed). -/
def hasIxSpec (d : Dmmeta.Db) (ix : Indexed) : Bool :=
  match ix.field.reftype with
  | .Llist | .Rbtree | .Bheap => true
  | .Thash => match d.attr? .thash ix.ownerName ix.field.name with
    | some (.thash _ _ _ _) => true
    | _ => false
  | _ => false

/-- A counted `Inlary`'s call specifications, `qFind` and the frame rule
(card `inlary-rest`); the elements' disjointness and the indexes inside them
follow in `inlarySection`. -/
def inlaryVarSection (d : Dmmeta.Db) (ixs : List Indexed) (pf : Proved) (n : Nat) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let xr := xrefs.any (fun q => q.1 == ix.ctx.elem)
  let mut out := s!"theorem {t}_zok : Tpool.ZOk ctx_{t} structs program := by decide\n\n"
  for (nm, thm, as) in inlaryVarSpecs xr do
    let lead := if as.contains "!S" then s!"ctx_{t} structs {n}" else s!"ctx_{t} {n}"
    let args := " ".intercalate ((as.filter (· != "!S")).map (fun a =>
      if a == "!Z" then s!"{t}_zok" else if a == "!U" then s!"{ix.ctx.elem}_Unxref".quote else s!"{t}_lk_{a}"))
    let term := s!"@Inlary.{thm} {lead} program {args}"
    out := out ++ s!"/-- `{ix.ctx.fn nm}`: `Inlary.{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- `{ix.ctx.fn "qFind"}`: `Inlary.qFind_spec` for this field. -/
theorem {t}_qFind : type_of% (@Inlary.qFind_spec ctx_{t} program {t}_lk_qFind) :=
  @Inlary.qFind_spec ctx_{t} program {t}_lk_qFind

/-- What the count at `o` depends on: `Inlary.repN_reads` for this field. -/
theorem {t}_reads : type_of% (@Inlary.repN_reads ctx_{t} {n}) :=
  @Inlary.repN_reads ctx_{t} {n}

"
  return out

/-- The indexes inside an `Inlary` field's elements that have an `IxSpec`. -/
def inlaryInner (d : Dmmeta.Db) (ixs : List Indexed) (ix : Indexed) : List Indexed :=
  ixs.filter (fun j => j.ctx.owner == ix.ctx.elem && hasIxSpec d j)

/-- One `Inlary` field's section: the three functions, the elements'
disjointness, and per index inside the element with an `IxSpec`, the frame
law between elements (`Inlary.insert_keeps`, `Inlary.remove_keeps`). -/
def inlarySection (d : Dmmeta.Db) (ixs : List Indexed) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let n := (inlaryBound d ix).getD 0
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Inlary`, {n} elements) -/\n\n"
  out := out ++ lookups pf s!"ctx_{t}" ++ "\n"
  -- card `inlary-rest`: a counted `Inlary`'s specifications instead
  if inlaryCounted d ix then out := out ++ inlaryVarSection d ixs pf n
  for (op, term) in (if inlaryCounted d ix then [] else [("N", s!"@Inlary.n_spec ctx_{t} {n} program {t}_lk_N"),
      ("Find", s!"@Inlary.find_spec ctx_{t} {n} program {t}_lk_Find (by decide)"),
      ("qFind", s!"@Inlary.qFind_spec ctx_{t} program {t}_lk_qFind"),
      ("Max", s!"@Inlary.max_spec ctx_{t} {n} program {t}_lk_Max")]) do
    out := out ++ s!"/-- `{ix.ctx.fn op}`: `Inlary.{op.decapitalize}_spec` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  out := out ++ s!"/-- No path below element `i` overlaps one below element `j ≠ i`: `Inlary.elem_disj`. -/
theorem {t}_disj (o : Path) \{i j : Nat} (hij : i ≠ j) (s u : List PathStep) :
    (pathApp (Inlary.elemP o ctx_{t}.fld i) s).overlaps (pathApp (Inlary.elemP o ctx_{t}.fld j) u) = false :=
  Inlary.elem_disj hij s u

"
  for j in inlaryInner d ixs ix do
    let tj := tag j
    let kb := if j.field.reftype == .Rbtree then " (key : Path → Nat)" else ""
    let spec := ixSpecTerm d j "key"
    for (nm, thm) in [("insertKeeps", "insert_keeps"), ("removeKeeps", "remove_keeps")] do
      let term := s!"fun O => @Inlary.{thm} program {ixCtxTerm j} ({spec}) O ctx_{t}.fld"
      out := out ++ s!"/-- `{j.ownerName}.{j.field.name}` inside two elements of `{ix.ownerName}.{ix.field.name}`:
`Inlary.{thm}` for that index. -/
theorem {t}_{tj}_{nm}{kb} : type_of% ({term}) :=
  {term}

"
  return out

/-- One covered element's section: the lookups, its indexes as `Xref.Ix`
terms over the call's state, the static check (`rfl`), and the two call
specifications. -/
def xrefSection (d : Dmmeta.Db) (e : Ident) (xs : List XrefIx) (pools : List String := []) : String := Id.run do
  let ks := xs.zipIdx
  let D := (xs.map (fun x => (ixDepth x.ix.field.reftype).getD 0)).foldl max 0
  let binders := String.join (ks.map (fun (x, k) =>
    (if x.ix.field.reftype == .Rbtree then s!" (key_{k} : Path → Nat)" else "") ++
    s!" (o_{k} : Path) (v_{k} : List Path) (b_{k} : Bool) (pv_{k} : Option Path)"))
  let args := String.join (ks.map (fun (x, k) =>
    (if x.ix.field.reftype == .Rbtree then s!" key_{k}" else "") ++ s!" o_{k} v_{k} b_{k} pv_{k}"))
  let spec (x : XrefIx) (k : Nat) : String := ixSpecTerm d x.ix s!"key_{k}"
  let ixs := ",\n    ".intercalate (ks.map (fun (x, k) => s!"⟨xr_{e}_{k}, {spec x k}, o_{k}, v_{k}, b_{k}, pv_{k}⟩"))
  let mut out := s!"/-! ## `{e}`: the cross-references -/\n\n"
  out := out ++ s!"theorem {e}_lk_XrefMaybe : lookupFun program \"{e}_XrefMaybe\" = .ok (xrefMaybeDef \"{e}\" xs_{e}) := by rfl\n"
  out := out ++ s!"theorem {e}_lk_Unxref : lookupFun program \"{e}_Unxref\" = .ok (unxrefDef \"{e}\" xs_{e}) := by rfl\n\n"
  out := out ++ s!"/-- `{e}`'s indexes in an xref call: each index's `IxSpec`, and the call's
state of it — owner, view, the condition (or, for `Unxref`, the flag), the
`via`. -/
def {e}_ix{binders} : List (Xref.Ix program) :=
  [ {ixs} ]

theorem {e}_static{binders} :
    Xref.staticOkB ({e}_ix{args}) {D} = true := by rfl

/-- `{e}_XrefMaybe`: `Xref.xrefMaybe_spec` for this element. -/
theorem {e}_XrefMaybe{binders} (q : Path) (m : Mem) :
    type_of% (@Xref.xrefMaybe_spec program \"{e}\" ({e}_ix{args}) q {D} m {e}_lk_XrefMaybe ({e}_static{args})) :=
  @Xref.xrefMaybe_spec program \"{e}\" ({e}_ix{args}) q {D} m {e}_lk_XrefMaybe ({e}_static{args})

/-- `{e}_Unxref`: `Xref.unxref_spec` for this element. -/
theorem {e}_Unxref{binders} (q : Path) (m : Mem) :
    type_of% (@Xref.unxref_spec program \"{e}\" ({e}_ix{args}) q {D} m {e}_lk_Unxref ({e}_static{args})) :=
  @Xref.unxref_spec program \"{e}\" ({e}_ix{args}) q {D} m {e}_lk_Unxref ({e}_static{args})

"
  for pt in pools do
    let term := s!"fun (m : Mem) (o : Path) (b : Nat) (F L : List Nat) => @Delete.delete_spec program ctx_{pt} structs \"{e}\" ({e}_ix{args}) {D} m o b F L {e}_lk_Unxref {pt}_lk_Delete {pt}_zok {pt}_nextIn ({pt}_delOk{args}) ({e}_static{args})"
    out := out ++ s!"/-- The pool's names are apart from `{e}`'s indexes, and the row's written fields are scalars. -/
theorem {pt}_delOk{binders} : Delete.DelOk ctx_{pt} structs ({e}_ix{args}) := of_decide_eq_true rfl

/-- `{pt}_Delete` for this element: `Unxref`, then back on the free list (`Delete.delete_spec`). -/
theorem {pt}_DeleteX{binders} : type_of% ({term}) :=
  {term}

"
  return out

/-- One `Smallstr` field's section: the lookups by `amc`'s names, and each
call specification, law and requirement property of `Amcc.Gen.Smallstr`. -/
def smallstrSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let n := (smallstrLen d ix).getD 0
  let nm := s!"(Templates.Smallstr.names ctx_{t}.owner ctx_{t}.fld)"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Smallstr`, rpascal, {n} bytes) -/\n\n"
  for (op, tm, _) in pf.ops do
    let acc := match op with
      | "Init" => "init" | "N" => "size" | "Max" => "max" | "Getary" => "getary"
      | "SetStrptr" => "setStrptr" | "AddStrptr" => "addStrptr" | _ => "add"
    out := out ++ s!"theorem {t}_lk_{op} : lookupFun program {nm}.{acc} = .ok ({tm}) := by rfl\n"
  out := out ++ "\n"
  let base := s!"ctx_{t}.owner ctx_{t}.fld"
  for (nm', thm, args) in [("Init", "init_spec", s!"{base} program {t}_lk_Init"),
      ("InitRep", "init_rep", s!"ctx_{t}.fld {n}"), ("InitWrites", "init_writes", s!"ctx_{t}.fld"),
      ("N", "n_spec", s!"{base} {n} program {t}_lk_N"),
      ("Max", "max_spec", s!"{base} {n} program {t}_lk_Max"),
      ("AddRoom", "add_room", s!"{base} {n} program {t}_lk_Add (by decide)"),
      ("AddFull", "add_full", s!"{base} {n} program {t}_lk_Add (by decide)"),
      ("Add", "add_spec", s!"{base} {n} program {t}_lk_Add (by decide)"),
      ("NInit", "n_init", s!"{base} program {t}_lk_N"),
      ("NAdd", "n_add", s!"{base} {n} program {t}_lk_Add {t}_lk_N (by decide)"),
      ("NLeMax", "n_le_max", s!"{base} {n} program {t}_lk_N {t}_lk_Max (by decide)"),
      ("AddKeepsPrefix", "add_keeps_prefix", s!"{base} {n} program {t}_lk_Add (by decide)"),
      -- card `smallstr-strptr` (`Gen/SmallstrStrptr.lean`)
      ("Getary", "getary_spec", s!"{base} {n} program {t}_lk_Getary"),
      ("GetaryRep", "getary_rep", s!"ctx_{t}.fld {n}"),
      ("GetaryValue", "getary_value", s!"{base} {n} program {t}_lk_Getary"),
      ("SetStrptr", "setStrptr_spec", s!"{base} {n} program {t}_lk_SetStrptr (by decide)"),
      ("AddStrptr", "addStrptr_spec", s!"{base} {n} program {t}_lk_AddStrptr (by decide)"),
      ("SetStrptrValue", "setStrptr_value",
        s!"{base} {n} program {t}_lk_SetStrptr (by decide)"),
      ("AddStrptrValue", "addStrptr_value",
        s!"{base} {n} program {t}_lk_AddStrptr (by decide)"),
      ("SetStrptrSrc", "setStrptr_src", s!"{base} {n} program {t}_lk_SetStrptr (by decide)"),
      ("AddStrptrSrc", "addStrptr_src", s!"{base} {n} program {t}_lk_AddStrptr (by decide)"),
      ("AddStrptrKeepsPrefix", "addStrptr_keeps_prefix",
        s!"{base} {n} program {t}_lk_AddStrptr (by decide)"),
      ("SetStrptrSelf", "setStrptr_self", s!"{base} {n} program {t}_lk_SetStrptr (by decide)"),
      ("SetStrptrGetary", "setStrptr_getary",
        s!"{base} {n} program {t}_lk_SetStrptr (by decide)"),
      ("AddStrptrSelf", "addStrptr_self",
        s!"{base} {n} program {t}_lk_AddStrptr (by decide)")] do
    let term := s!"@Smallstr.{thm} {args}"
    out := out ++ s!"/-- `{ix.ownerName}.{ix.field.name}`: `Smallstr.{thm}` for this field. -/
theorem {t}_{nm'} : type_of% ({term}) :=
  {term}

"
  return out

/-- One `Varlen` field's section (card `varlen`): the lookups by `amc`'s
names, and each theorem of `Amcc.Gen.Varlen` for the field. -/
def varlenSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let n := varlenCap d ix
  let nm := s!"(Templates.Varlen.names ctx_{t}.owner ctx_{t}.fld)"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Varlen`, {n} bytes) -/\n\n"
  for (op, tm, _) in pf.ops do
    let acc := match op with
      | "Init" => "init" | "N" => "size" | "Addr" => "addr" | "Getary" => "getary"
      | _ => "readStrptr"
    out := out ++ s!"theorem {t}_lk_{op} : lookupFun program {nm}.{acc} = .ok ({tm}) := by rfl\n"
  out := out ++ "\n"
  let base := s!"ctx_{t}.owner ctx_{t}.fld"
  let lkR := s!"{t}_lk_ReadStrptrMaybe"
  for (nm', thm, args) in [("Init", "init_spec", s!"{base} program {t}_lk_Init"),
      ("InitRep", "init_rep", s!"ctx_{t}.fld {n}"), ("InitWrites", "init_writes", s!"ctx_{t}.fld"),
      ("N", "n_spec", s!"{base} {n} program {t}_lk_N"),
      ("Addr", "addr_spec", s!"{base} {n} program {t}_lk_Addr"),
      ("Getary", "getary_spec", s!"{base} {n} program {t}_lk_Getary"),
      ("GetaryRep", "getary_rep", s!"ctx_{t}.fld {n}"),
      ("ReadStrptrMaybe", "readStrptr_spec", s!"{base} {n} program {lkR} (by decide)"),
      ("NInit", "n_init", s!"{base} program {t}_lk_N"),
      ("ReadStrptrGetary", "readStrptr_getary",
        s!"{base} {n} program {lkR} {t}_lk_Getary (by decide)"),
      ("RepLengthLe", "rep_length_le", s!"ctx_{t}.fld {n}"),
      ("ReadStrptrOk", "readStrptr_ok", s!"{base} {n} program {lkR} (by decide)"),
      ("ReadStrptrLong", "readStrptr_long", s!"{base} {n} program {lkR} (by decide)"),
      ("ReadStrptrSrc", "readStrptr_src", s!"{base} {n} program {lkR} (by decide)"),
      ("ReadStrptrSelf", "readStrptr_self", s!"{base} {n} program {lkR} (by decide)")] do
    let term := s!"@Varlen.{thm} {args}"
    out := out ++ s!"/-- `{ix.ownerName}.{ix.field.name}`: `Varlen.{thm}` for this field. -/
theorem {t}_{nm'} : type_of% ({term}) :=
  {term}

"
  return out

/-- One `Fbuf` field's section (card `fbuf`): the lookups by `amc`'s names, and
each theorem of `Amcc.Gen.Fbuf` for the field. -/
def fbufSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let (k, n, input) := (fbufOf d ix).getD (.bytebuf, 0, false)
  let kt := fbufKindTerm k
  let line := k == .linebuf
  let nm := s!"(Templates.Fbuf.names ctx_{t}.owner ctx_{t}.fld)"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Fbuf`, {n} bytes) -/\n\n"
  for (op, tm, _) in pf.ops do
    let acc := match op with
      | "Init" => "init" | "Max" => "max" | "N" => "size" | "RemoveAll" => "removeAll"
      | "Shift" => "shift" | "SkipBytes" => "skipBytes" | "SkipMsg" => "skipMsg"
      | "WriteAll" => "writeAll" | "ScanMsg" => "scanMsg" | "GetMsg" => "getMsg" | _ => "msg"
    out := out ++ s!"theorem {t}_lk_{op} : lookupFun program {nm}.{acc} = .ok ({tm}) := by rfl\n"
  if input && line then
    out := out ++ s!"theorem {t}_lk_find : lookupFun program \"span_find_byte\" = .ok Amcc.Gen.SpanLib.findByteDef := by rfl\n"
  out := out ++ "\n"
  let base := s!"ctx_{t}.owner ctx_{t}.fld {n} program"
  let lk (op : String) := s!"{t}_lk_{op}"
  let hF := if line then s!"(fun _ => {t}_lk_find)" else "(fun h => Templates.Fbuf.Kind.noConfusion h)"
  let thms : List (String × String × String) :=
    [ ("Init", "init_spec", s!"{base} {lk "Init"} {kt}"), ("Max", "max_spec", s!"{base} {lk "Max"}")
    , ("N", "n_spec", s!"{base} {lk "N"}"), ("RemoveAll", "removeAll_spec", s!"{base} {lk "RemoveAll"}")
    , ("Shift", "shift_spec", s!"{base} {lk "Shift"}")
    , ("SkipBytes", "skipBytes_spec", s!"{base} {lk "SkipBytes"} (by decide)")
    , ("SkipMsg", "skipMsg_spec", s!"{base} {kt} {lk "SkipMsg"} (by decide)")
    , ("WriteAll", "writeAll_spec", s!"{base} {lk "Shift"} {lk "WriteAll"} (by decide)")
    , ("NLeMax", "n_le_max", s!"ctx_{t}.fld {n}"), ("RepMsgOk", "rep_msgOk", s!"ctx_{t}.fld {n}")
    , ("WriteAllN", "writeAll_n", s!"{base} {lk "Shift"} {lk "WriteAll"} {lk "N"} (by decide)")
    , ("WriteAllFits", "writeAll_fits", s!"{base} {lk "Shift"} {lk "WriteAll"} (by decide)") ] ++
    (if input then
      [ ("ScanMsg", "scanMsg_spec", s!"{base} {kt} {lk "ScanMsg"} {hF} (by decide)")
      , ("GetMsg", "getMsg_spec", s!"{base} {kt} {lk "GetMsg"} {lk "ScanMsg"} {hF} (by decide)")
      , ("Msg", "msg_spec", s!"{base} {lk "Msg"}")
      , ("GetMsgMsg", "getMsg_msg", s!"{base} {kt} {lk "GetMsg"} {lk "ScanMsg"} {hF} {lk "Msg"} (by decide)") ] ++
      (if line then
        [ ("GetMsgLine", "getMsg_line", s!"{base} {lk "GetMsg"} {lk "ScanMsg"} {t}_lk_find (by decide)")
        , ("GetMsgNoneLine", "getMsg_none_line", s!"{base} {lk "GetMsg"} {lk "ScanMsg"} {t}_lk_find (by decide)")
        , ("SkipMsgLine", "skipMsg_line",
            s!"{base} {lk "GetMsg"} {lk "ScanMsg"} {t}_lk_find {lk "SkipMsg"} (by decide)") ]
      else [])
    else [])
  for (nm', thm, args) in thms do
    let term := s!"@Fbuf.{thm} {args}"
    out := out ++ s!"/-- `{ix.ownerName}.{ix.field.name}`: `Fbuf.{thm}` for this field. -/
theorem {t}_{nm'} : type_of% ({term}) :=
  {term}

"
  return out

/-! ### card `cursors` -/

/-- A field's cursor functions: the cursor (`curs`, `delcurs`, `unordcurs`),
the operation, the term that builds it from the context `C`, and whether it
is internal. -/
def cursFuns (d : Dmmeta.Db) (ix : Indexed) : List (String × String × String × Bool) :=
  let arr (k nArgs : String) : List (String × String × String × Bool) :=
    [ (k, "Reset", s!"Curs.aResetDef @C {k.quote}", false), (k, "ValidQ", s!"Curs.aValidQDef @C {k.quote} {nArgs}", false)
    , (k, "Access", s!"Curs.aAccessDef @C {k.quote}", false), (k, "Next", s!"Curs.aNextDef @C {k.quote}", false) ]
  match cursEmit d ix with
  | none => []
  | some _ =>
    match ix.field.reftype with
    | .Llist => [("curs", false), ("delcurs", true)].flatMap (fun (k, del) =>
        [ (k, "Reset", s!"Curs.lResetDef @C {k.quote} {del}", false), (k, "ValidQ", s!"Curs.lValidQDef @C {k.quote}", false)
        , (k, "Access", s!"Curs.lAccessDef @C {k.quote}", false), (k, "Next", s!"Curs.lNextDef @C {k.quote} {del}", false) ])
    -- card `tier4`: the list cursor on an `Rbtree`'s threaded list (`curs` only)
    | .Rbtree =>
        [ ("curs", "Reset", "Curs.lResetDef @C \"curs\" false", false), ("curs", "ValidQ", "Curs.lValidQDef @C \"curs\"", false)
        , ("curs", "Access", "Curs.lAccessDef @C \"curs\"", false), ("curs", "Next", "Curs.lNextDef @C \"curs\" false", false) ]
    | .Thash =>
      [ ("curs", "Scan", "Curs.tScanDef @C \"curs\"", true), ("curs", "Reset", "Curs.tResetDef @C \"curs\"", false)
      , ("curs", "ValidQ", "Curs.lValidQDef @C \"curs\"", false), ("curs", "Access", "Curs.lAccessDef @C \"curs\"", false)
      , ("curs", "Next", "Curs.tNextDef @C \"curs\"", false) ]
    | .Bheap => arr "unordcurs" "@C.args"
    | .Inlary => arr "curs" (if inlaryCounted d ix then "@C.args" else "[]")
    | _ => arr "curs" "@C.args"

/-- The cursor functions as operations of the field (for the coverage list
and `lookups`); a `Bheap` also gets `qFind`, internal. -/
def cursOps (d : Dmmeta.Db) (ix : Indexed) : List (String × String × Bool) :=
  let C := s!"ctx_{tag ix}"
  (if ix.field.reftype == .Bheap && (cursEmit d ix).isSome then [("qFind", s!"Ptrary.qFindDef {C}", true)] else []) ++
  (cursFuns d ix).map (fun (k, op, tm, i) => (s!"{k}_{op}", tm.replace "@C" C, i))

def withCurs (d : Dmmeta.Db) (pf : Proved) : Proved := { pf with ops := pf.ops ++ cursOps d pf.ix }

/-- A field's cursor section: the lookups, as `Curs.fnN` names them, and the
call specifications. -/
def cursSection (d : Dmmeta.Db) (pf : Proved) : String := Id.run do
  let ix := pf.ix
  let t := tag ix
  let fs := cursFuns d ix
  if fs.isEmpty then return ""
  let thashG := if (strKeyOf d ix).isNone && !isNuHash d ix then s!"th_{t}.toG" else s!"th_{t}"
  let who : String := match ix.field.reftype with
    | .Ptrary => if isHeapPtrary d ix then s!"ph_{t}" else s!"pa_{t}"
    | .Bheap => s!"bh_{t}"
    | .Thash => thashG
    | .Rbtree => s!"tr_{t}"   -- card `tier4`
    | _ => s!"ctx_{t}"
  let C := match ix.field.reftype with
    | .Ptrary | .Bheap | .Thash | .Rbtree => s!"{who}.c"
    | _ => who
  let mut out := s!"/-! ### `{ix.ownerName}.{ix.field.name}`'s cursors (card `cursors`) -/\n\n"
  for (k, op, tm, _) in fs do
    out := out ++ s!"theorem {t}_ck_{k}_{op} : lookupFun program (Curs.fnN {C} {k.quote} {op.quote}) = .ok ({tm.replace "@C" C}) := by rfl\n"
  out := out ++ "\n"
  let ck (k op : String) : String := s!"{t}_ck_{k}_{op}"
  let n := (inlaryBound d ix).getD 0
  let specs : List (String × String × String) := match ix.field.reftype with
    | .Llist =>
      [ ("curs_Reset", "lReset_spec", s!"@Curs.lReset_spec {C} \"curs\" program {ck "curs" "Reset"} {t}_lk_First")
      , ("curs_ValidQ", "lValidQ_spec", s!"@Curs.lValidQ_spec {C} \"curs\" program {ck "curs" "ValidQ"}")
      , ("curs_Access", "lAccess_spec", s!"@Curs.lAccess_spec {C} \"curs\" program {ck "curs" "Access"}")
      , ("curs_Next", "lNext_spec", s!"@Curs.lNext_spec {C} \"curs\" program {ck "curs" "Next"} {t}_lk_Next")
      , ("delcurs_Reset", "dReset_spec",
          s!"@Curs.dReset_spec {C} \"delcurs\" program {ck "delcurs" "Reset"} {t}_lk_First {t}_lk_Next")
      , ("delcurs_ValidQ", "dValidQ_spec", s!"@Curs.dValidQ_spec {C} \"delcurs\" program {ck "delcurs" "ValidQ"}")
      , ("delcurs_Access", "dAccess_spec", s!"@Curs.dAccess_spec {C} \"delcurs\" program {ck "delcurs" "Access"}")
      , ("delcurs_Next", "dNext_spec", s!"@Curs.dNext_spec {C} \"delcurs\" program {ck "delcurs" "Next"} {t}_lk_Next")
      , ("curs_keeps", "lkeeps", s!"@Curs.lkeeps {C}") ]
    -- card `tier4`
    | .Rbtree =>
      [ ("curs_Reset", "Rbtree.rReset_spec", s!"@Rbtree.rReset_spec {who} \"curs\" program {ck "curs" "Reset"} {t}_lk_First")
      , ("curs_ValidQ", "lValidQ_spec", s!"@Curs.lValidQ_spec {C} \"curs\" program {ck "curs" "ValidQ"}")
      , ("curs_Access", "lAccess_spec", s!"@Curs.lAccess_spec {C} \"curs\" program {ck "curs" "Access"}")
      , ("curs_Next", "Rbtree.rNext_spec", s!"@Rbtree.rNext_spec {who} \"curs\" program {ck "curs" "Next"} {t}_lk_Next")
      , ("curs_keeps", "Rbtree.rkeeps", s!"@Rbtree.rkeeps {who}") ]
    | .Thash =>
      [ ("curs_Scan", "G.tScan_spec", s!"@ThashC.G.tScan_spec {who} \"curs\" program {ck "curs" "Scan"}")
      , ("curs_Reset", "G.tReset_spec", s!"@ThashC.G.tReset_spec {who} \"curs\" program {ck "curs" "Reset"} {ck "curs" "Scan"}")
      , ("curs_ValidQ", "G.tValidQ_spec", s!"@ThashC.G.tValidQ_spec {who} \"curs\" program {ck "curs" "ValidQ"}")
      , ("curs_Access", "G.tAccess_spec", s!"@ThashC.G.tAccess_spec {who} \"curs\" program {ck "curs" "Access"}")
      , ("curs_Next", "G.tNext_spec", s!"@ThashC.G.tNext_spec {who} \"curs\" program {ck "curs" "Next"} {ck "curs" "Scan"}")
      , ("curs_keeps", "G.tkeeps", s!"@ThashC.G.tkeeps {who}") ]
    | .Inlary =>
      [ ("curs_Reset", "In.reset", s!"@Curs.In.reset {C} program {ck "curs" "Reset"}")
      , (if inlaryCounted d ix then ("curs_ValidQ", "In.validQV", s!"@Curs.In.validQV {C} {n} program {ck "curs" "ValidQ"} {t}_lk_N")
         else ("curs_ValidQ", "In.validQ", s!"@Curs.In.validQ {C} {n} program {ck "curs" "ValidQ"} {t}_lk_N (by decide)"))
      , ("curs_Access", "In.access", s!"@Curs.In.access {C} program {ck "curs" "Access"} {t}_lk_qFind")
      , ("curs_Next", "In.next", s!"@Curs.In.next {C} program {ck "curs" "Next"}") ]
    | rt =>
      let (ns, k, lead) : String × String × String := match rt with
        | .Ptrary => (if isHeapPtrary d ix then "PtrH" else "Ptr", "curs", who)
        | .Bheap => ("Bh", "unordcurs", who)
        | .Lary => ("La", "curs", s!"{who} structs")
        | _ => ("Ta", "curs", s!"{who} structs")
      [ (s!"{k}_Reset", s!"{ns}.reset", s!"@Curs.{ns}.reset {lead} program {ck k "Reset"}")
      , (s!"{k}_ValidQ", s!"{ns}.validQ", s!"@Curs.{ns}.validQ {lead} program {ck k "ValidQ"} {t}_lk_N")
      , (s!"{k}_Access", s!"{ns}.access", s!"@Curs.{ns}.access {lead} program {ck k "Access"} {t}_lk_qFind")
      , (s!"{k}_Next", s!"{ns}.next", s!"@Curs.{ns}.next {lead} program {ck k "Next"}") ] ++
      (if rt == .Ptrary || rt == .Bheap then [(s!"{k}_keeps", s!"{ns}.keeps", s!"@Curs.{ns}.keeps {who}")] else []) ++
      (if rt == .Bheap then [("unordcurs_arr", "Bh.bheap_arr", s!"@Curs.Bh.bheap_arr {who}")] else [])
  for (nm, thm, term) in specs do
    out := out ++ s!"/-- `{ix.ctx.fn nm}`: `{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  return out

/-- A `Ufind` field's section: `Valid` by `decide`, lookups, all 9 call specs and `rep_reads` (card `ufind`). -/
def ufindSection (pf : Proved) : String := Id.run do
  let t := tag pf.ix
  let mut out := s!"/-! ## `{pf.ix.ownerName}.{pf.ix.field.name}` (`Ufind`) -/\n\n"
  out := out ++ s!"theorem {t}_valid : Ufind.Valid ctx_{t} := by decide\n\n"
  for (op, tm, _) in pf.ops do
    out := out ++ s!"theorem {t}_lk_{op} : lookupFun program (ctx_{t}.fn {op.quote}) = .ok ({tm}) := by rfl\n"
  out := out ++ "\n"
  let specs : List (String × String × String) :=
    [ ("N", "n_spec", s!"@Ufind.n_spec ctx_{t} program {t}_lk_N")
    , ("NClass", "nclass_spec", s!"@Ufind.nclass_spec ctx_{t} program {t}_lk_NClass")
    , ("Insert", "insert_spec", s!"@Ufind.insert_spec ctx_{t} program {t}_valid {t}_lk_Insert")
    , ("Root", "root_spec", s!"@Ufind.root_spec ctx_{t} program {t}_lk_Root")
    , ("Find", "find_spec", s!"@Ufind.find_spec ctx_{t} program {t}_valid {t}_lk_Find")
    , ("UnionSame", "union_same", s!"@Ufind.union_same ctx_{t} program {t}_valid {t}_lk_Union {t}_lk_Find")
    , ("UnionMerged", "union_merged", s!"@Ufind.union_merged ctx_{t} program {t}_valid {t}_lk_Union {t}_lk_Find")
    , ("SameQ", "sameQ_spec", s!"@Ufind.sameQ_spec ctx_{t} program {t}_valid {t}_lk_SameQ {t}_lk_Find")
    , ("ClassN", "classN_spec", s!"@Ufind.classN_spec ctx_{t} program {t}_valid {t}_lk_ClassN {t}_lk_Find")
    , ("reads", "rep_reads", s!"@Ufind.rep_reads ctx_{t}") ]
  for (nm, thm, term) in specs do
    out := out ++ s!"/-- `{pf.ix.ctx.fn nm}`: `Ufind.{thm}` for this field. -/\ntheorem {t}_{nm} : type_of% ({term}) :=\n  {term}\n\n"
  return out

/-- A proved field's section, by its reftype. -/
def sectionOf (d : Dmmeta.Db) (ixs : List Indexed) (pf : Proved) : String :=
  (match pf.rt with
  | .Ufind => ufindSection pf
  | .Rbtree => rbtreeSection pf
  | .Tpool => tpoolSection d ixs pf
  | .Thash => thashSection d pf
  | .Ptr => ptrSection pf ++ (if ptrIndexed d pf.ix then ptrIxSection pf else "")   -- card `tier3-small`
  | .Bitfld => bitfldSection pf   -- card `tier3-small`
  | .Charset => charsetSection d pf   -- card `tier4`
  | .Val => bitsetSection d pf ++ bitcursSection pf   -- card `tier5-triage` (card `t6a`: `bitcurs`)
  | .Alias => aliasSection d pf   -- card `t6a`
  | .Delptr => delptrSection pf   -- card `t6a`
  | .Inlary => inlarySection d ixs pf
  | .Tary => tarySection pf
  | .Lary => larySection d ixs pf   -- card `lary`
  | .Bheap => bheapSection pf
  | .Smallstr => smallstrSection d pf
  | .Ptrary => if isHeapPtrary d pf.ix then ptraryHSection pf else ptrarySection d pf   -- cards `ptrary`, `ptrary-rest`
  -- card `varlen`
  | .Varlen => varlenSection d pf
  -- card `fbuf`
  | .Fbuf => fbufSection d pf
  | _ => llistSection pf)
  ++ cursSection d pf   -- card `cursors`

/-- The emitter call that builds a field's functions, as text (`none`: the
field has none). The arguments are `emitField`'s. -/
def emitTerm (d : Dmmeta.Db) (unxrefOf : CSubset.Ident → Option CSubset.Ident) (ix : Indexed) : Option String :=
  let t := tag ix
  match ix.field.reftype with
  | .Llist => some s!"(Llist.emit ctx_{t}).funs"
  | .Ufind => some s!"(Ufind.emit ctx_{t}).funs"
  | .Rbtree => some s!"(Rbtree.emit tr_{t}.c tr_{t}.key tr_{t}.kt).funs"
  | .Bheap => some s!"(Bheap.emitAll bh_{t}.c bh_{t}.key bh_{t}.kt bh_{t}.cond).funs"   -- card `bheap-rest`
  | .Thash =>
    if ix.openHash then some s!"(Ohash.emit oh_{t}.c oh_{t}.key oh_{t}.kt).funs"
    else
      let u := if isNuHash d ix then " false" else ""
      match strKeyOf d ix with
      | some k => some s!"(Thash.emitStr th_{t}.c {k.quote}{u}).funs"
      | none =>
        let T := if isNuHash d ix then s!"thg_{t}" else s!"th_{t}"
        some s!"(Thash.emit {T}.c {T}.key {T}.kt{u}).funs"
  | .Tary => some s!"(Tary.emit ctx_{t} structs).funs"
  -- card `ptrary`
  | .Ptrary =>
    if isHeapPtrary d ix then some s!"(PtraryHeap.emit ctx_{t}).funs" else   -- card `ptrary-rest`
    -- card `t5c`: and its sort functions
    some (s!"(Ptrary.emit ctx_{t} {d.ptraryUnique ix.ownerName ix.field.name}).funs" ++
      (if (sortOfIx d ix).isSome then s!" ++ Sort.funs so_{t}" else ""))
  | .Lary => some s!"(Lary.emit ctx_{t} structs ({pr (unxrefOf ix.ctx.elem)})).funs"   -- card `lary`
  | .Ptr => some (if ptrIndexed d ix then s!"(Ptr.emitX ctx_{t}).funs" else s!"(Ptr.emit ctx_{t}).funs")
  | .Bitfld => some s!"(Bitfld.emit bf_{t}).funs"   -- card `tier3-small`
  | .Charset => some s!"(Charset.emit ctx_{t} cs_{t}).funs"   -- card `tier4`
  | .Val => some s!"(Bitset.emit bs_{t} pms_{t}).funs ++ Bitcurs.funs bs_{t}"   -- card `tier5-triage` (card `t6a`: `bitcurs`)
  | .Alias => some s!"(Alias.emit al_{t}).funs"   -- card `t6a`
  | .Delptr => some s!"(Delptr.emit dp_{t}).funs"   -- card `t6a`
  | .Tpool => some s!"(Tpool.emit ctx_{t} structs ({pr (unxrefOf ix.ctx.elem)})).funs"
  | .Inlary =>
    match (d.find? ix.field.arg).bind Dmmeta.Ctype.scalar, d.inlaryMax? ix.ownerName ix.field.name with
    | none, some n =>
      -- card `inlary-rest`: `Max`; the counted form
      if inlaryCounted d ix then some s!"(Inlary.emitV ctx_{t} structs {n} ({pr (unxrefOf ix.ctx.elem)})).funs"
      else some s!"(Inlary.emitF ctx_{t} {n}).funs"
    | _, _ => none
  | .Smallstr =>
    (smallstrLen d ix).map fun n =>
      s!"Templates.Smallstr.defsFor (Templates.Smallstr.names ctx_{t}.owner ctx_{t}.fld) " ++
        s!"ctx_{t}.owner ctx_{t}.fld {n}"
  -- card `varlen`
  | .Varlen =>
    some (s!"Templates.Varlen.defsFor (Templates.Varlen.names ctx_{t}.owner ctx_{t}.fld) " ++
      s!"ctx_{t}.owner ctx_{t}.fld {varlenCap d ix}")
  -- card `fbuf`
  | .Fbuf =>
    (fbufOf d ix).map fun (k, n, i) =>
      s!"Templates.Fbuf.defsFor (Templates.Fbuf.names ctx_{t}.owner ctx_{t}.fld) " ++
        s!"ctx_{t}.owner {fbufKindTerm k} {n} {i}"
  | _ => none

/-- A field's cursor functions (`Schema.cursEmit`), as text. -/
def cursTerm (d : Dmmeta.Db) (ix : Indexed) : Option String :=
  let t := tag ix
  (cursEmit d ix).map fun _ =>
    match ix.field.reftype with
    | .Llist => s!"(Curs.llistEmit ctx_{t}).funs"
    | .Rbtree => s!"(Curs.rbtreeEmit ctx_{t}).funs"   -- card `tier4`
    | .Thash => s!"(Curs.thashEmit ctx_{t}).funs"
    | .Bheap => s!"(Curs.bheapEmit ctx_{t}).funs"
    | .Inlary => if inlaryCounted d ix then s!"(Curs.arrEmit ctx_{t} ctx_{t}.args).funs" else s!"(Curs.arrEmit ctx_{t} []).funs"
    | _ => s!"(Curs.arrEmit ctx_{t} ctx_{t}.args).funs"

/-- The check file: the generator re-run on the spec, its output compared with
`program`. Kept out of the client's file because the re-run is the slow part
(it interprets the whole generator); the smoke test builds it. It imports the
schema's module under the prefix `pre` (`Amcc.Generated` in this repository). -/
def emitCheck (stem : String) (p : Program) (pre : String := "Amcc.Generated") : String :=
  let names := p.funs.map (·.name)
  s!"import {pre}.{(String.singleton (stem.get 0).toUpper) ++ stem.drop 1}

/-!
# `{stem}`: the program is the generator's

Generated by AMCC from `{stem}.ssim`. Do not edit. The spec reads and is
accepted; `program` is what the generator builds from it,
and it is well-formed. checked by: `scripts/smoke.sh`
-/

namespace Generated.{stem}

#guard (Ssim.readDb spec).isOk
#guard Dmmeta.check schema.layoutSorted == []
#guard program == (Amcc.Gen.genSchema schema).toOption.getD default
#guard CSubset.Wf.check program == []
#guard program.funs.map (·.name) == {repr names}

end Generated.{stem}
"

/-- The module name of a schema's files: `wide` → `Wide`. -/
def modName (stem : String) : String := (String.singleton (stem.get 0).toUpper) ++ stem.drop 1

/-! ## The database view (round 3) -/

/-- The value fields of a ctype, as struct fields: scalar `Val`s and `Pkey`s, `Upptr`s and `Ptr`s. -/
def valFields (d : Dmmeta.Db) (c : Dmmeta.Ctype) : List CSubset.Ident :=
  c.fields.filterMap fun f =>
    if (f.reftype == .Val || f.reftype == .Pkey) && ((d.find? f.arg).bind Dmmeta.Ctype.scalar).isSome then
      some (Dmmeta.mangle f.name)
    else if f.reftype == .Upptr || f.reftype == .Ptr then some (Dmmeta.mangle f.name)
    else none

/-- The ctype a struct name is. -/
def ctypeOf (d : Dmmeta.Db) (n : CSubset.Ident) : Option Dmmeta.Ctype :=
  d.ctypes.find? (fun c => Dmmeta.mangle c.name == n)

/-- A string list as a Lean term. -/
def strs (l : List String) : String := s!"[{", ".intercalate (l.map String.quote)}]"

/-- Split a list into non-empty chunks of size at most `k` (`k ≥ 1`). -/
private def chunkList {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  let step := max k 1
  let rec go : Nat → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | fuel + 1, ys =>
      ys.take step :: go fuel (ys.drop step)
  go (xs.length + 1) xs

/-- Emit a right-associated list-append chain of `items` (each a Lean term of type `List {ty}`)
in bounded-depth named chunks (`≤ 8` operands per `def`) so large generated modules elaborate
within the default OS thread stack on Linux. Returns `(helperDefs, finalExpr)`. -/
private def emitChunkedAppend (base ty : String) (items : List String) : String × String :=
  let rec go (fuel lvl : Nat) (cur : List String) (acc : String) : String × String :=
    match fuel with
    | 0 => (acc, " ++\n      ".intercalate cur)
    | fuel' + 1 =>
      if cur.isEmpty then (acc, "[]")
      else if cur.length ≤ 8 then (acc, " ++\n      ".intercalate cur)
      else
        let groups := chunkList 8 cur
        let (defsStr, names) := groups.zipIdx.foldl (fun (ds, ns) (grp, i) =>
          let nm := s!"{base}_{lvl}_{i}"
          let body := " ++\n    ".intercalate grp
          (ds ++ s!"def {nm} : List {ty} :=\n    {body}\n\n", ns ++ [nm])) ("", [])
        go fuel' (lvl + 1) names (acc ++ defsStr)
  go (items.length + 1) 0 items ""

/-- A function on `Fin n` by its values, as a match on the index. -/
def finFun (vals : List String) (dflt : String) : String :=
  "fun t => match t.val with" ++ String.join ((vals.zipIdx).map (fun (v, i) => s!" | {i} => {v}")) ++ s!" | _ => {dflt}"

/-- A dependent function on `Fin n` by its values, as equations. -/
def finEqs (name ty : String) (vals : List String) : String :=
  match vals.length with
  | 0 => s!"def {name} : {ty} := fun k => k.elim0\n"
  | n => s!"def {name} : {ty}\n" ++ String.join ((vals.zipIdx).map (fun (v, i) =>
      if i + 1 == n then s!"  | ⟨_ + {i}, _⟩ => {v}\n" else s!"  | ⟨{i}, _⟩ => {v}\n"))

/-- An index's `VIx`, over its field's facts in its `Spec` module. -/
def vixTerm (d : Dmmeta.Db) (ix : Indexed) : String :=
  let t := tag ix
  if ix.field.reftype == .Rbtree then
    s!"rbtreeV tr_{t} program {t}_valid {t}_names (by decide) {t}_lk_InsertImpl {t}_lk_Insert {t}_lk_RemoveImpl {t}_lk_Remove"
  else if ix.field.reftype == .Bheap then
    s!"bheapV bh_{t} program {t}_valid (by decide) {t}_lk_Insert {t}_lk_Reserve {t}_lk_Upheap {t}_lk_Downheap {t}_lk_Remove"
  else if ix.field.reftype == .Thash && ix.openHash then
    s!"ohashV oh_{t} program {t}_valid {t}_slotApart {t}_slotZero (by decide) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find {t}_lk_Remove"
  else if ix.field.reftype == .Thash then
    match strKeyInfoOf d ix, isNuHash d ix with
    | some (sk, n), false =>
      s!"thashStrV ctx_{t} {sk.quote} {n} program {t}_valid {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_span_eq {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find {t}_lk_Remove"
    | some (sk, n), true =>
      s!"thashStrNuV ctx_{t} {sk.quote} {n} program {t}_valid {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Remove"
    | none, true =>
      s!"thashNuV thg_{t} program {t}_valid (by decide) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Remove"
    | none, false =>
      s!"thashV th_{t} program {t}_valid (by decide) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_Find {t}_lk_Remove"
  else s!"llistV ctx_{t} program {t}_valid {t}_lk_Insert {t}_lk_Remove"

/-- All non-empty embedded `Val`/`Base` non-scalar struct field chains below ctype `ctName`,
returned as `(fieldChain, targetCtypeName)` pairs in prefix-first order (so every
non-empty prefix of any returned chain appears in the list). -/
private def subChainsOf (d : Dmmeta.Db) : Nat → CSubset.Ident → List (List CSubset.Ident × CSubset.Ident)
  | 0, _ => []
  | fuel + 1, ctName =>
    match ctypeOf d ctName with
    | none => []
    | some c =>
      c.fields.flatMap fun f =>
        if f.reftype == .Val || f.reftype == .Base then
          match d.find? f.arg with
          | some tc =>
            if tc.scalar.isNone then
              let fn := Dmmeta.mangle f.name
              let subCt := Dmmeta.mangle tc.name
              ([fn], subCt) :: (subChainsOf d fuel subCt).map (fun (fs, leafCt) => (fn :: fs, leafCt))
            else []
          | none => []
        else []

/-- All non-empty prefixes of a list. -/
private def nonEmptyPrefixes {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => [x] :: (nonEmptyPrefixes xs).map (x :: ·)

/-- Structured owner description discovered for a pool, index, or `Tary`. -/
private inductive DiscOwn where
  | root
  | rootInl (f : CSubset.Ident) (n : Nat)
  | rootSub (f : CSubset.Ident) (fs : List CSubset.Ident)
  | rows (i : Nat) (owner : CSubset.Ident)
  | inl (i : Nat) (owner : CSubset.Ident) (f : CSubset.Ident) (n : Nat)
  | sub (i : Nat) (owner : CSubset.Ident) (f : CSubset.Ident) (fs : List CSubset.Ident)
  deriving BEq

private def DiscOwn.toExpr : DiscOwn → String
  | .root            => ".root"
  | .rootInl f n     => s!".rootInl {f.quote} {n}"
  | .rootSub f fs    => s!".rootSub {f.quote} {strs fs}"
  | .rows i _        => s!".rows ⟨{i}, by decide⟩"
  | .inl i _ f n     => s!".inl ⟨{i}, by decide⟩ {f.quote} {n}"
  | .sub i _ f fs    => s!".sub ⟨{i}, by decide⟩ {f.quote} {strs fs}"

private def rootInlOwners (d : Dmmeta.Db) (ixs : List Indexed) : List (CSubset.Ident × Nat × CSubset.Ident) :=
  ixs.filterMap fun j =>
    if j.field.reftype == .Inlary && j.ctx.glob.isSome then
      (inlaryBound d j).map fun n => (j.ctx.fld, n, j.ctx.elem)
    else none

private def rootSubChains (d : Dmmeta.Db) : List (List CSubset.Ident × CSubset.Ident) :=
  match d.root with
  | some r => subChainsOf d (d.ctypes.length + 1) (Dmmeta.mangle r)
  | none => []

private def resolveOwn (d : Dmmeta.Db) (ixs : List Indexed) (pools : List Indexed) (ix : Indexed) : Option DiscOwn :=
  let poolOf (e : CSubset.Ident) : Option Nat := (pools.zipIdx.find? (fun (q, _) => q.ctx.elem == e)).map (·.2)
  let inlaries := ixs.filter (fun j => j.field.reftype == .Inlary && (inlaryBound d j).isSome)
  if ix.ctx.glob.isSome then some .root
  else match (rootInlOwners d ixs).find? (fun (_, _, e) => e == ix.ctx.owner) with
    | some (f, n, _) => some (.rootInl f n)
    | none =>
      match (rootSubChains d).find? (fun (_, e) => e == ix.ctx.owner) with
      | some (f :: fs, _) => some (.rootSub f fs)
      | _ =>
        match poolOf ix.ctx.owner with
        | some i => some (.rows i ix.ctx.owner)
        | none =>
          match inlaries.findSome? (fun j =>
              if j.ctx.elem == ix.ctx.owner then
                match poolOf j.ctx.owner, inlaryBound d j with
                | some i, some n => some (DiscOwn.inl i j.ctx.owner j.ctx.fld n)
                | _, _ => none
              else none) with
          | some ow => some ow
          | none =>
            pools.zipIdx.findSome? fun (q, i) =>
              match (subChainsOf d (d.ctypes.length + 1) q.ctx.elem).find? (fun (_, e) => e == ix.ctx.owner) with
              | some (f :: fs, _) => some (.sub i q.ctx.elem f fs)
              | _ => none

/-- Discover all `Tpool` fields reachable from the root in topological order
(root / root-inline / root-embedded pools first, then pools owned by rows,
inline-array elements, or embedded structs of already-discovered pools).
Returns `(pool, own)` pairs where every parent pool index is strictly smaller
than the child pool index (`VSch.PoolOrd`). -/
private def discoverPools (d : Dmmeta.Db) (ixs : List Indexed) : List (Indexed × DiscOwn) := Id.run do
  let allPools := ixs.filter (fun ix => ix.field.reftype == .Tpool)
  let inlaries := ixs.filter (fun ix => ix.field.reftype == .Inlary && (inlaryBound d ix).isSome)
  let rInls := rootInlOwners d ixs
  let rSubs := rootSubChains d
  let mut found : List (Indexed × DiscOwn) := []
  for q in allPools do
    if q.ctx.glob.isSome then
      found := found ++ [(q, .root)]
    else if let some (f, n, _) := rInls.find? (fun (_, _, e) => e == q.ctx.owner) then
      found := found ++ [(q, .rootInl f n)]
    else if let some (f :: fs, _) := rSubs.find? (fun (_, e) => e == q.ctx.owner) then
      found := found ++ [(q, .rootSub f fs)]
  let mut progress := true
  while progress do
    progress := false
    for q in allPools do
      if !found.any (fun (r, _) => r.ctx == q.ctx) then
        let poolIdx (e : CSubset.Ident) : Option Nat :=
          (found.zipIdx.find? (fun ((r, _), _) => r.ctx.elem == e)).map (·.2)
        let own? : Option DiscOwn :=
          match poolIdx q.ctx.owner with
          | some i => some (.rows i q.ctx.owner)
          | none =>
            match inlaries.findSome? (fun j =>
                if j.ctx.elem == q.ctx.owner then
                  match poolIdx j.ctx.owner, inlaryBound d j with
                  | some i, some n => some (DiscOwn.inl i j.ctx.owner j.ctx.fld n)
                  | _, _ => none
                else none) with
            | some ow => some ow
            | none =>
              found.zipIdx.findSome? fun ((r, _), i) =>
                match (subChainsOf d (d.ctypes.length + 1) r.ctx.elem).find? (fun (_, e) => e == q.ctx.owner) with
                | some (f :: fs, _) => some (.sub i r.ctx.elem f fs)
                | _ => none
        if let some ow := own? then
          found := found ++ [(q, ow)]
          progress := true
  return found

private def stepsAsFlds : List PathStep → Option (List CSubset.Ident)
  | [] => some []
  | .fld g :: rest => (stepsAsFlds rest).map (g :: ·)
  | .idx _ :: _ => none

/-- **The schema's view file**: its `VSch`, the names check, and the pools and indexes by name. -/
def viewFile (stem pre : String) (d : Dmmeta.Db) (ixs : List Indexed) : String := Id.run do
  let M := (String.singleton (stem.get 0).toUpper) ++ stem.drop 1
  let root := (d.root.bind (fun r => d.find? r))
  let g := match d.root with | some r => rootGlobal r | none => ""
  let poolPairs := discoverPools d ixs
  let pools := poolPairs.map (·.1)
  let hasNonRootPool := poolPairs.any (fun (_, ow) => ow != .root)
  let poolOf (e : CSubset.Ident) : Option Nat := (pools.zipIdx.find? (fun (q, _) => q.ctx.elem == e)).map (·.2)
  let inlaries := ixs.filter (fun ix => ix.field.reftype == .Inlary && (inlaryBound d ix).isSome)
  let ownOf (ix : Indexed) : Option DiscOwn := resolveOwn d ixs pools ix
  let vixs := ixs.filter (fun ix => hasIxSpec d ix && (ownOf ix).isSome && (poolOf ix.ctx.elem).isSome)
  let taries := ixs.filter (fun ix => ix.field.reftype == .Tary && (ownOf ix).isSome)
  let allRootInls : List (CSubset.Ident × Nat × CSubset.Ident) :=
    rootInlOwners d ixs
  let usedRootInls : List (CSubset.Ident × Nat) :=
    (allRootInls.map fun (f, n, _) => (f, n)).eraseDups
  let allRootSubs : List (List CSubset.Ident × CSubset.Ident) :=
    rootSubChains d
  let usedRootSubs : List (List CSubset.Ident) :=
    (allRootSubs.map (·.1)).eraseDups
  let subChainsOfPool (e : CSubset.Ident) : List (List CSubset.Ident × CSubset.Ident) :=
    subChainsOf d (d.ctypes.length + 1) e
  let subsOf (e : CSubset.Ident) : List (List CSubset.Ident) :=
    ((subChainsOfPool e).map (·.1)).eraseDups
  let hasPoolSubs := pools.any (fun q => !(subsOf q.ctx.elem).isEmpty)
  let strFldsOf (e : CSubset.Ident) : List (CSubset.Ident × Nat) :=
    let fromSmallstr := ixs.filterMap fun ix =>
      if ix.field.reftype == .Smallstr && ix.ctx.owner == e then
        match smallstrLen d ix with
        | some n => if n < 256 then some (ix.ctx.fld, n) else none
        | none => none
      else none
    let fromHash := vixs.filterMap fun ix =>
      if ix.ctx.elem == e then strKeyInfoOf d ix else none
    (fromSmallstr ++ fromHash).eraseDups
  let hasStrFlds := pools.any (fun q => !(strFldsOf q.ctx.elem).isEmpty)
  let hasStrHash := vixs.any (fun ix => ix.field.reftype == .Thash && (strKeyInfoOf d ix).isSome)
  let keyOf (ix : Indexed) : String :=
    if ix.field.reftype == .Rbtree || ix.field.reftype == .Bheap then s!"some {(sortKey d ix).1.quote}"
    else if ix.field.reftype == .Thash && (strKeyOf d ix).isNone then s!"some {(hashKey d ix).1.quote}"
    else "none"
  let valsOf (e : CSubset.Ident) : List CSubset.Ident := ((ctypeOf d e).map (valFields d)).getD []
  let inlsOf (e : CSubset.Ident) : List (CSubset.Ident × Nat × CSubset.Ident) :=
    inlaries.filterMap (fun j => if j.ctx.owner == e then (inlaryBound d j).map (fun n => (j.ctx.fld, n, j.ctx.elem)) else none)
  let np := pools.length
  let ni := vixs.length
  let ixStrImport := if hasStrHash then "import Amcc.View.IxStr\n" else ""
  let mut out := s!"import {pre}.{M}Specs
import Amcc.View.Ary
import Amcc.View.ReadOnly
{ixStrImport}
/-!
# `{stem}`: the database view

Generated by AMCC. Do not edit.

The view of `program` (`Amcc/View`): its pools, its indexes that have an
`IxSpec`, and its value fields. `view_names` is the names check, by `decide`.
A client cites `view_names` and the rules of `Amcc/View/Triple.lean`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.View

"
  out := out ++ finEqs "vixc" s!"Fin {ni} → FieldCtx" (vixs.map (fun ix => s!"ctx_{tag ix}"))
  out := out ++ "\n" ++ finEqs "vixv" s!"(k : Fin {ni}) → VIx program (vixc k)" (vixs.map (vixTerm d))
  let poolOwnLine :=
    if hasNonRootPool then
      s!"\n  poolOwn := {finFun (poolPairs.map (fun (_, ow) => s!"({ow.toExpr} : Own {np})")) s!"(.root : Own {np})"}"
    else ""
  let rootInlsLine :=
    if !usedRootInls.isEmpty then s!"\n  rootInls := {pr usedRootInls}" else ""
  let rootSubsLine :=
    if !usedRootSubs.isEmpty then s!"\n  rootSubs := {pr usedRootSubs}" else ""
  let subsLine :=
    if hasPoolSubs then
      s!"\n  subs := {finFun (pools.map (fun q => pr (subsOf q.ctx.elem))) "[]"}"
    else ""
  let strFldsLine :=
    if hasStrFlds then
      s!"\n  strFlds := {finFun (pools.map (fun q => pr (strFldsOf q.ctx.elem))) "[]"}"
    else ""
  let rootInlValsLine :=
    if allRootInls.isEmpty then ""
    else
      let body := String.join (allRootInls.map fun (a, _, e) =>
        s!"if a == {a.quote} then {strs (valsOf e)} else ") ++ "[]"
      s!"\n  rootInlVals := fun a => {body}"
  let rootSubValsLine :=
    if allRootSubs.isEmpty then ""
    else
      let body := String.join (allRootSubs.map fun (path, e) =>
        s!"if path == {strs path} then {strs (valsOf e)} else ") ++ "[]"
      s!"\n  rootSubVals := fun path => {body}"
  let subValsLine :=
    if !hasPoolSubs then ""
    else
      let perPool := pools.map fun q =>
        let cs := subChainsOfPool q.ctx.elem
        String.join (cs.map fun (path, leafCt) =>
          s!"if path == {strs path} then {strs (valsOf leafCt)} else ") ++ "[]"
      s!"\n  subVals := fun t path => " ++ (finFun perPool "[]" |>.replace "fun t => " "")
  out := out ++ s!"
def view : VSch program where
  g := {g.quote}
  np := {np}
  pool := {finFun (pools.map (fun q => s!"ctx_{tag q}")) (match pools.getLast? with | some q => s!"ctx_{tag q}" | none => "default")}{poolOwnLine}
  structs := structs
  ni := {ni}
  ixc := vixc
  ix := vixv
  own := {finFun (vixs.map (fun ix => s!"({((ownOf ix).map DiscOwn.toExpr).getD ".root"} : Own {np})")) s!"(.root : Own {np})"}
  elem := {if vixs.isEmpty then "fun k => k.elim0" else finFun (vixs.map (fun ix => s!"(⟨{(poolOf ix.ctx.elem).getD 0}, by decide⟩ : Fin {np})")) s!"(⟨0, by decide⟩ : Fin {np})"}
  keyF := {finFun (vixs.map keyOf) "none"}
  keyN := fun _ => natOfV
  rootVals := {strs ((root.map (valFields d)).getD [])}
  rowVals := {finFun (pools.map (fun q => strs (valsOf q.ctx.elem))) "[]"}
  inls := {finFun (pools.map (fun q => s!"{pr ((inlsOf q.ctx.elem).map (fun (a, n, _) => (a, n)))}")) "[]"}{rootInlsLine}{rootSubsLine}{subsLine}{strFldsLine}
  tarys := [{", ".intercalate (taries.map (fun ix => s!"(ctx_{tag ix}, ({((ownOf ix).map DiscOwn.toExpr).getD ".root"} : Own {np}))"))}]
  inlVals := fun t a => {finFun (pools.map (fun q => String.join ((inlsOf q.ctx.elem).map (fun (a, _, e) =>
      s!"if a == {a.quote} then {strs (valsOf e)} else ")) ++ "[]")) "[]" |>.replace "fun t => " ""}{rootInlValsLine}{rootSubValsLine}{subValsLine}
  hf := by decide

/-- The names keep the view's parts apart. -/
theorem view_names : view.NamesOk := view.namesOk_of (by decide)

/-- A new row of every pool holds its zeros where the view needs them. -/
theorem view_zero : view.ZeroOk := view.zeroOk_of (by decide)

"
  for (q, i) in pools.zipIdx do
    out := out ++ s!"/-- The pool `{q.ownerName}.{q.field.name}` (`{q.ctx.elem}` rows). -/\ndef p_{q.ctx.elem} : Fin view.np := ⟨{i}, by decide⟩\n"
  for (ix, k) in vixs.zipIdx do
    out := out ++ s!"/-- The index `{ix.ownerName}.{ix.field.name}` (`{ix.field.reftype.name}`). -/\ndef i_{tag ix} : Fin view.ni := ⟨{k}, by decide⟩\n"
  out := out ++ s!"\nend Generated.{stem}\n"
  return out

/-- Pure mirror of `Tpool.Zw` leaf paths (no proof imports needed in `Statements`). -/
private def zwLeafPaths (structs : List StructDef) : Nat → Ty → List (List PathStep)
  | 0, _ => []
  | _ + 1, .scalar _ => [[]]
  | _ + 1, .ptr _ => [[]]
  | n + 1, .strct s =>
    match structs.find? (fun d => d.name == s) with
    | some sd => sd.fields.flatMap (fun (f, t) => (zwLeafPaths structs n t).map (fun q => .fld f :: q))
    | none => []
  | n + 1, .arr t k =>
    (List.range k).flatMap (fun i => (zwLeafPaths structs n t).map (fun q => .idx i :: q))
  | _ + 1, .span => []

/-- **The schema's generic-store file**: `storeCfg`, `storeProofs`, `storeProg_wf`,
`storeProg_c17Ok`, and named aliases for every pool, `Tary`, scalar/pool-upptr field,
`Tary` leaf field, and `VIx` index (`Amcc.View.GStore`). -/
def storeFile (stem pre : String) (d : Dmmeta.Db) (p : Program) (ixs : List Indexed) : String := Id.run do
  let M := modName stem
  let root := d.root.bind (fun r => d.find? r)
  let g := match d.root with | some r => rootGlobal r | none => ""
  let poolPairs := discoverPools d ixs
  let pools := poolPairs.map (·.1)
  let poolOf (e : CSubset.Ident) : Option Nat := (pools.zipIdx.find? (fun (q, _) => q.ctx.elem == e)).map (·.2)
  let inlaries := ixs.filter (fun ix => ix.field.reftype == .Inlary && (inlaryBound d ix).isSome)
  let ownOf (ix : Indexed) : Option DiscOwn := resolveOwn d ixs pools ix
  let vixs := ixs.filter (fun ix => hasIxSpec d ix && (ownOf ix).isSome && (poolOf ix.ctx.elem).isSome)
  let taries := ixs.filter (fun ix => ix.field.reftype == .Tary && (ownOf ix).isSome)
  let valsOf (e : CSubset.Ident) : List CSubset.Ident := ((ctypeOf d e).map (valFields d)).getD []
  let inlsOf (e : CSubset.Ident) : List (CSubset.Ident × Nat × CSubset.Ident) :=
    inlaries.filterMap (fun j => if j.ctx.owner == e then (inlaryBound d j).map (fun n => (j.ctx.fld, n, j.ctx.elem)) else none)
  let allRootInls : List (CSubset.Ident × Nat × CSubset.Ident) :=
    rootInlOwners d ixs
  let allRootSubs : List (List CSubset.Ident × CSubset.Ident) :=
    rootSubChains d
  let subChainsOfPool (e : CSubset.Ident) : List (List CSubset.Ident × CSubset.Ident) :=
    subChainsOf d (d.ctypes.length + 1) e
  let subsOf (e : CSubset.Ident) : List (List CSubset.Ident) :=
    ((subChainsOfPool e).map (·.1)).eraseDups
  let strFldsOf (e : CSubset.Ident) : List (CSubset.Ident × Nat) :=
    let fromSmallstr := ixs.filterMap fun ix =>
      if ix.field.reftype == .Smallstr && ix.ctx.owner == e then
        match smallstrLen d ix with
        | some n => if n < 256 then some (ix.ctx.fld, n) else none
        | none => none
      else none
    let fromHash := vixs.filterMap fun ix =>
      if ix.ctx.elem == e then strKeyInfoOf d ix else none
    (fromSmallstr ++ fromHash).eraseDups
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let xcovElems := (xrefs.filter (fun (_, xs) => xrefCovered xs)).map (·.1)
  let structFieldTy (sn fn : CSubset.Ident) : Option Ty :=
    (p.structs.find? (·.name == sn)).bind fun sd => (sd.fields.find? (·.1 == fn)).map (·.2)
  let isFlatPool (q : Indexed) : Bool :=
    let inls := (inlsOf q.ctx.elem).map (fun (a, n, _) => (a, n))
    let subs := subsOf q.ctx.elem
    let strs := strFldsOf q.ctx.elem
    let leafOk : List PathStep → Bool
      | [.fld f] => !inls.any (fun a => a.1 == f) && !subs.contains [f] &&
          !strs.any (fun x => x.1 == f)
      | [.fld f, .idx i] => strs.any (fun x => x.1 == f && decide (i < x.2 + 1))
      | [.fld a, .idx i, .fld _] => inls.any (fun x => x.1 == a && decide (i < x.2))
      | st =>
        match stepsAsFlds st with
        | some fs =>
          let pref := fs.dropLast
          !pref.isEmpty && subs.contains pref && !subs.contains fs
        | none => false
    (zwLeafPaths p.structs (2 * p.structs.length + 2) (.strct q.ctx.elem)).all leafOk
  -- Per-pool deletion eligibility: `0` = disabled, `1` = noUnxref, `2` = withUnxref
  let poolDelKind (q : Indexed) : Nat :=
    if !isFlatPool q then 0
    else match xrefs.find? (fun x => x.1 == q.ctx.elem) with
      | none => 1
      | some (_, xs) =>
        let okCov := xcovElems.contains q.ctx.elem
        let okVix := xs.all (fun x => vixs.any (fun v => v.ctx == x.ix.ctx && v.ctx.elem == q.ctx.elem))
        let okVia := xs.all (fun x => match x.via with | none => true | some v => (valsOf q.ctx.elem).contains v)
        if okCov && okVix && okVia then 2 else 0
  let instTyStr : String :=
    match d.root with
    | some r =>
      let rn := Dmmeta.mangle r
      if p.structs.any (·.name == rn) then s!".strct {rn.quote}" else ".scalar .u64"
    | none => ".scalar .u64"
  -- Registered scalar/pool-upptr fields across all `Own` targets:
  -- `(aliasName, tgtExpr, fld, fieldTyExpr, ctypeDotFld)`
  let mut regFields : List (String × String × CSubset.Ident × String × String) := []
  let mut seenFieldShims : List String := []
  let mut seenFieldAliases : List String := []
  let mut fieldTargets : List (CSubset.Ident × String × String × String) := []
  if let some rc := root then
    let rsn := Dmmeta.mangle rc.name
    if p.globals.any (·.name == g) then
      fieldTargets := fieldTargets ++ [(rsn, ".root", g, "f_root")]
      for (a, n, elemCt) in allRootInls do
        fieldTargets := fieldTargets ++ [(elemCt, s!".rootInl {a.quote} {n}", s!"{g}__inl_{a}", s!"f_root_{a}")]
      for (path, leafCt) in allRootSubs do
        match path with
        | a :: fs =>
          let chain := "_".intercalate (a :: fs)
          fieldTargets := fieldTargets ++ [(leafCt, s!".rootSub {a.quote} {strs fs}", s!"{g}__sub_{chain}", s!"f_root_{chain}")]
        | [] => pure ()
  for (q, ti) in pools.zipIdx do
    let esn := q.ctx.elem
    fieldTargets := fieldTargets ++ [(esn, s!".rows ⟨{ti}, by decide⟩", esn, s!"f_{esn}")]
    for (a, n, elemCt) in inlsOf esn do
      fieldTargets := fieldTargets ++ [(elemCt, s!".inl ⟨{ti}, by decide⟩ {a.quote} {n}", s!"{esn}__inl_{a}", s!"f_{esn}_{a}")]
    for (path, leafCt) in subChainsOfPool esn do
      match path with
      | a :: fs =>
        let chain := "_".intercalate (a :: fs)
        fieldTargets := fieldTargets ++ [(leafCt, s!".sub ⟨{ti}, by decide⟩ {a.quote} {strs fs}", s!"{esn}__sub_{chain}", s!"f_{esn}_{chain}")]
      | [] => pure ()
  for (tgtCt, tgtExpr, shimTag, aliasPre) in fieldTargets do
    if let some tc := ctypeOf d tgtCt then
      for f in tc.fields do
        let fn := Dmmeta.mangle f.name
        let shimKey := s!"{shimTag}_{fn}"
        if !seenFieldShims.contains shimKey then
          let fty? : Option String :=
            if f.reftype == .Val || f.reftype == .Pkey then
              match (d.find? f.arg).bind Dmmeta.Ctype.scalar with
              | some st =>
                if structFieldTy tgtCt fn == some (.scalar st) then some s!".scalar {pr st}" else none
              | none => none
            else if f.reftype == .Upptr || f.reftype == .Ptr then
              let tgt := Dmmeta.mangle f.arg
              match poolOf tgt with
              | some pt =>
                if structFieldTy tgtCt fn == some (.ptr (.strct tgt)) then some s!".upptr ⟨{pt}, by decide⟩" else none
              | none => none
            else none
          if let some ftyStr := fty? then
            let baseNm := s!"{aliasPre}_{fn}"
            let nm := if seenFieldAliases.contains baseNm then s!"f_{shimTag}_{fn}" else baseNm
            regFields := regFields ++ [(nm, tgtExpr, fn, ftyStr, s!"{tgtCt}.{fn}")]
            seenFieldShims := shimKey :: seenFieldShims
            seenFieldAliases := nm :: seenFieldAliases
  -- Registered rpascal Smallstr fields on pool rows: `(aliasName, ti, fld, cap, specTag, ctypeDotFld)`
  let mut regStrFields : List (String × Nat × CSubset.Ident × Nat × String × String) := []
  let mut seenStrShims : List String := []
  for (q, ti) in pools.zipIdx do
    let esn := q.ctx.elem
    for ix in ixs do
      if ix.field.reftype == .Smallstr && ix.ctx.owner == esn then
        if let some n := smallstrLen d ix then
          if n < 256 then
            let fn := ix.ctx.fld
            let shimKey := s!"{esn}_{fn}"
            if !seenStrShims.contains shimKey then
              regStrFields := regStrFields ++ [(s!"sf_{esn}_{fn}", ti, fn, n, tag ix, s!"{esn}.{fn}")]
              seenStrShims := shimKey :: seenStrShims
  -- Registered Tary leaf fields: `(aliasName, ai, fld, scalarTyExpr, ctypeDotFld)`
  let mut regAryFields : List (String × Nat × CSubset.Ident × String × String) := []
  let mut seenAryShims : List String := []
  for (ix, ai) in taries.zipIdx do
    let esn := ix.ctx.elem
    let leafPaths := zwLeafPaths p.structs (2 * p.structs.length + 2) (.strct esn)
    if let some ec := ctypeOf d esn then
      for f in ec.fields do
        let fn := Dmmeta.mangle f.name
        let shimKey := s!"{tag ix}_{fn}"
        if !seenAryShims.contains shimKey && (f.reftype == .Val || f.reftype == .Pkey) then
          if let some st := (d.find? f.arg).bind Dmmeta.Ctype.scalar then
            if structFieldTy esn fn == some (.scalar st) && leafPaths.any (fun q => q == [.fld fn]) then
              regAryFields := regAryFields ++ [(s!"af_{tag ix}_{fn}", ai, fn, pr st, s!"{esn}.{fn}")]
              seenAryShims := shimKey :: seenAryShims
  -- Per-index metadata: `none` only if a unique hash key isn't in `rowVals`
  let ixMetaTerm (ix : Indexed) : Option String :=
    let t := tag ix
    if ix.field.reftype == .Rbtree then
      some s!"IxMeta.rbtree tr_{t}"
    else if ix.field.reftype == .Bheap then
      some s!"IxMeta.bheap bh_{t}"
    else if ix.field.reftype == .Thash && ix.openHash then
      if (valsOf ix.ctx.elem).contains (hashKey d ix).1 then some s!"IxMeta.ohash oh_{t}" else none
    else if ix.field.reftype == .Thash && (strKeyOf d ix).isSome then
      match strKeyOf d ix with
      | some sk =>
        if isNuHash d ix then some s!"IxMeta.thashStrNu th_{t}"
        else some s!"IxMeta.thashStr th_{t} {sk.quote}"
      | none => none
    else if ix.field.reftype == .Thash && isNuHash d ix then
      some s!"IxMeta.thashNu thg_{t}"
    else if ix.field.reftype == .Thash then
      if (valsOf ix.ctx.elem).contains (hashKey d ix).1 then some s!"IxMeta.thash th_{t}" else none
    else
      some s!"IxMeta.llist ctx_{t}"
  let mut out := s!"import {pre}.{M}View
import Amcc.View.GStore
import Amcc.View.Start
import Amcc.Codegen.FastCheck

/-!
# `{stem}`: generic-store configuration and proof bundle

Generated by AMCC. Do not edit.

Exposes `storeCfg : StoreCfg view`, `storeProofs : StoreProofs view storeCfg`,
`storeProg_wf`, `storeProg_c17Ok`, and named aliases for every pool, `Tary`,
scalar/upptr field, `Tary` element field, and `VIx` index in `{stem}.ssim`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic Amcc.View Amcc.View.GStore

"
  -- Named Tary aliases
  for (ix, ai) in taries.zipIdx do
    out := out ++ s!"/-- The `Tary` `{ix.ownerName}.{ix.field.name}`. -/\ndef a_{tag ix} : Fin view.tarys.length := ⟨{ai}, by decide⟩\n"
  if !taries.isEmpty then out := out ++ "\n"
  -- StoreCfg
  let delMatch :=
    if pools.isEmpty then "fun _ => false"
    else finFun (pools.map (fun q => if poolDelKind q > 0 then "true" else "false")) "false"
  let fieldsList :=
    if regFields.isEmpty then "[]"
    else "[\n    " ++ ",\n    ".intercalate (regFields.map fun (_, tgt, fn, fty, _) =>
      s!"({tgt}, {fn.quote}, {fty})") ++ "\n  ]"
  let strFieldsList :=
    if regStrFields.isEmpty then "[]"
    else "[\n    " ++ ",\n    ".intercalate (regStrFields.map fun (_, ti, fn, cap, _, _) =>
      s!"(⟨{ti}, by decide⟩, {fn.quote}, {cap})") ++ "\n  ]"
  let aryFieldsList :=
    if regAryFields.isEmpty then "[]"
    else "[\n    " ++ ",\n    ".intercalate (regAryFields.map fun (_, ai, fn, sty, _) =>
      s!"(⟨{ai}, by decide⟩, {fn.quote}, {sty})") ++ "\n  ]"
  let ixMetaFun :=
    if vixs.isEmpty then "fun _ => none"
    else finFun (vixs.map (fun ix => match ixMetaTerm ix with | some tm => s!"some ({tm})" | none => "none")) "none"
  out := out ++ s!"/-- Full generic-store configuration for `{stem}`. -/
def storeCfg : StoreCfg view where
  instTy      := {instTyStr}
  poolAllocOk := fun _ => true
  poolDelOk   := {delMatch}
  poolRsvOk   := fun _ => true
  fields      := {fieldsList}
  strFields   := {strFieldsList}
  aryOk       := fun _ => true
  aryFields   := {aryFieldsList}
  ixMeta      := {ixMetaFun}

"
  -- Named field, string-field, and array-field aliases
  for ((nm, _, _, _, _), idx) in regFields.zipIdx do
    out := out ++ s!"def {nm} : Fin storeCfg.fields.length := ⟨{idx}, by decide⟩\n"
  if !regFields.isEmpty then out := out ++ "\n"
  for ((nm, _, _, _, _, _), idx) in regStrFields.zipIdx do
    out := out ++ s!"def {nm} : Fin storeCfg.strFields.length := ⟨{idx}, by decide⟩\n"
  if !regStrFields.isEmpty then out := out ++ "\n"
  for ((nm, _, _, _, _), idx) in regAryFields.zipIdx do
    out := out ++ s!"def {nm} : Fin storeCfg.aryFields.length := ⟨{idx}, by decide⟩\n"
  if !regAryFields.isEmpty then out := out ++ "\n"
  -- IsRbtree witnesses for Rbtree indexes
  for ix in vixs do
    if ix.field.reftype == .Rbtree then
      let t := tag ix
      out := out ++ s!"/-- `IsRbtree` witness for `{ix.ownerName}.{ix.field.name}`. -/
def isRbtree_{t} : IsRbtree view i_{t} where
  t          := tr_{t}
  hc         := rfl
  hR         := fun _ _ _ _ h => h
  hv         := {t}_valid
  hok        := {t}_names
  hkt        := by decide
  hcnt       := rfl
  hlkFirst   := {t}_lk_First
  hlkLast    := {t}_lk_Last
  hlkNext    := {t}_lk_Next
  hlkPrev    := {t}_lk_Prev
  hlkFind    := {t}_lk_Find
  hlkFirstGe := {t}_lk_FirstGe
  hlkLastLt  := {t}_lk_LastLt

"
  -- Well-formedness and C17Ok
  out := out ++ s!"theorem storeBase_wf : program.wf = true :=
  Codegen.FastCheck.wf_of_wfFast (by decide)

theorem storeBase_c17Ok : Codegen.CCompileProof.C17Ok program = true :=
  Codegen.FastCheck.c17Ok_of_wf_and_extra storeBase_wf (by decide)

theorem storeProg_wf : (storeProg view storeCfg).wf = true :=
  Codegen.FastCheck.wf_of_wfFast (by decide)

theorem storeProg_c17Ok : Codegen.CCompileProof.C17Ok (storeProg view storeCfg) = true :=
  c17Ok_storeProg view storeCfg storeBase_c17Ok storeProg_wf

"
  -- StoreProofs fields
  let poolAllocBody : String :=
    if pools.isEmpty then "    exact t.elim0\n"
    else
      "    match t with\n" ++ String.join (pools.zipIdx.map fun (q, i) =>
        let t := tag q
        s!"    | ⟨{i}, _⟩ => exact ⟨{t}_zok, {t}_lk_AllocMaybe⟩\n")
  let poolDelBody : String :=
    if pools.isEmpty then "    exact t.elim0\n"
    else
      "    match t with\n" ++ String.join (pools.zipIdx.map fun (q, i) =>
        let t := tag q
        let elem := q.ctx.elem
        match poolDelKind q with
        | 1 => s!"    | ⟨{i}, _⟩ => change PoolDelProof view ⟨{i}, by decide⟩; exact PoolDelProof.noUnxref (by decide) {t}_nextIn {t}_zok {t}_lk_Delete\n"
        | 2 => s!"    | ⟨{i}, _⟩ => change PoolDelProof view ⟨{i}, by decide⟩; exact PoolDelProof.withUnxref (by decide) {t}_nextIn {t}_zok {elem.quote} xs_{elem} {elem}_lk_Unxref {t}_lk_Delete (xrefs_in_vixs_of_allB (by decide)) (via_mem_of_allB (by decide))\n"
        | _ => s!"    | ⟨{i}, _⟩ => simp [storeCfg] at ht\n")
  let poolRsvBody : String :=
    if pools.isEmpty then "    exact t.elim0\n"
    else
      "    match t with\n" ++ String.join (pools.zipIdx.map fun (q, i) =>
        let t := tag q
        s!"    | ⟨{i}, _⟩ => exact ⟨{t}_nextIn, {t}_zok, {t}_lk_Reserve⟩\n")
  let strBody : String :=
    if regStrFields.isEmpty then "    exact i.elim0\n"
    else
      "    match i with\n" ++ String.join (regStrFields.zipIdx.map fun ((_, ti, fn, cap, st, _), idx) =>
        s!"    | ⟨{idx}, _⟩ => change StrProof view ⟨{ti}, by decide⟩ {fn.quote} {cap}; exact ⟨by decide, by decide, {st}_lk_Init, {st}_lk_Add, {st}_lk_SetStrptr⟩\n")
  let aryBody : String :=
    if taries.isEmpty then "    exact ai.elim0\n"
    else
      "    match ai with\n" ++ String.join (taries.zipIdx.map fun (ix, ai) =>
        let t := tag ix
        s!"    | ⟨{ai}, _⟩ => exact \{ hgl := rfl, hz := {t}_zok, hlkAM := {t}_lk_AbsReserveMaybe, hlkN := {t}_lk_N, hlkA := {t}_lk_Alloc, hlkR := {t}_lk_Reserve, hlkAR := {t}_lk_AbsReserve, hlkQF := {t}_lk_qFind, hlkRL := {t}_lk_RemoveLast, hlkRA := {t}_lk_RemoveAll, hlkRel := {t}_lk_Release }\n")
  let ixBody : String :=
    if vixs.isEmpty then "    exact k.elim0\n"
    else
      "    match k with\n" ++ String.join (vixs.zipIdx.map fun (ix, k) =>
        let t := tag ix
        match ixMetaTerm ix with
        | none => s!"    | ⟨{k}, _⟩ => simp [storeCfg] at hm\n"
        | some _ =>
          let prf :=
            if ix.field.reftype == .Rbtree then
              s!"ixProof_rbtree view view_names isRbtree_{t} rfl (by decide) {t}_lk_InsertImpl {t}_lk_Insert {t}_lk_RemoveImpl {t}_lk_Remove rfl"
            else if ix.field.reftype == .Bheap then
              s!"ixProof_bheap view view_names rfl rfl {t}_valid (by decide) {t}_lk_Insert {t}_lk_Reserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Upheap {t}_lk_Downheap {t}_lk_Remove rfl"
            else if ix.field.reftype == .Thash && ix.openHash then
              s!"ixProof_ohash view view_names rfl rfl {t}_valid {t}_slotApart {t}_slotZero (by decide) (by decide) rfl (fun _ => rfl) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Find {t}_lk_Remove rfl"
            else if ix.field.reftype == .Thash && (strKeyInfoOf d ix).isSome then
              if isNuHash d ix then
                s!"ixProof_thashStrNu view view_names rfl rfl {t}_valid {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Remove rfl"
              else
                s!"ixProof_thashStr view view_names rfl rfl {t}_valid (by decide) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_span_eq {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Find {t}_lk_Remove rfl"
            else if ix.field.reftype == .Thash && isNuHash d ix then
              s!"ixProof_thashNu view view_names rfl rfl {t}_valid (by decide) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Remove rfl"
            else if ix.field.reftype == .Thash then
              s!"ixProof_thash view view_names rfl rfl {t}_valid (by decide) (by decide) rfl (fun _ => rfl) {t}_lk_InsertMaybe {t}_lk_Hash {t}_lk_Reserve {t}_lk_AbsReserve {t}_lk_AbsReserveMaybe {t}_lk_Release {t}_lk_Find {t}_lk_Remove rfl"
            else
              s!"ixProof_llist view view_names rfl rfl {t}_valid {t}_lk_Insert {t}_lk_Remove {t}_lk_First {t}_lk_Next rfl"
          s!"    | ⟨{k}, _⟩ =>\n      change IxProof view ⟨{k}, by decide⟩ im\n      simp only [storeCfg, Option.some.injEq] at hm\n      subst hm\n      exact {prf}\n")
  out := out ++ s!"/-- Complete `StoreProofs` bundle for `{stem}` under `storeCfg`. -/
def storeProofs : StoreProofs view storeCfg where
  hN  := view_names
  hZ  := view_zero
  hkn := fun _ _ => rfl
  hnd := (Codegen.CCompileProof.wf_unpack storeProg_wf).2.2.1
  poolAlloc t ht := by
{poolAllocBody}
  poolDel t ht := by
{poolDelBody}
  poolRsv t ht := by
{poolRsvBody}
  str i := by
{strBody}
  ary ai hai := by
{aryBody}
  ix k im hm := by
{ixBody}
"
  -- Per-schema store coverage declarations and kernel-checked completeness theorem
  let allFields : List (Dmmeta.Ctype × Dmmeta.Field) :=
    d.ctypes.flatMap fun c => c.fields.map fun f => (c, f)
  let fieldName (c : Dmmeta.Ctype) (f : Dmmeta.Field) : String :=
    s!"{Dmmeta.mangle c.name}.{Dmmeta.mangle f.name}"
  let isIxReftype : Dmmeta.Reftype → Bool
    | .Llist | .Rbtree | .Thash | .Bheap | .Atree | .Ptrary => true
    | _ => false
  let isContainerReftype (rt : Dmmeta.Reftype) : Bool :=
    rt == .Tpool || isIxReftype rt || rt == .Tary
  let declPools : List String :=
    (allFields.filter fun (_, f) => f.reftype == .Tpool).map fun (c, f) => fieldName c f
  let declIxs : List String :=
    (allFields.filter fun (_, f) => isIxReftype f.reftype).map fun (c, f) => fieldName c f
  let declTarys : List String :=
    (allFields.filter fun (_, f) => f.reftype == .Tary).map fun (c, f) => fieldName c f
  let declFields : List String :=
    (allFields.filter fun (_, f) => !isContainerReftype f.reftype).map fun (c, f) => fieldName c f
  let expPoolsSet : List String :=
    pools.map fun q => s!"{q.ctx.owner}.{q.ctx.fld}"
  let expIxsSet : List String :=
    vixs.filterMap fun ix => (ixMetaTerm ix).map fun _ => s!"{ix.ctx.owner}.{ix.ctx.fld}"
  let expTarysSet : List String :=
    taries.map fun ix => s!"{ix.ctx.owner}.{ix.ctx.fld}"
  let rootName? : Option CSubset.Ident := root.map fun rc => Dmmeta.mangle rc.name
  let subParentFields (baseCt : CSubset.Ident) (chains : List (List CSubset.Ident × CSubset.Ident)) : List String :=
    chains.filterMap fun (path, _) =>
      match path.reverse with
      | [] => none
      | [f1] => some s!"{baseCt}.{f1}"
      | last :: prefRev =>
        let pref := prefRev.reverse
        (chains.find? fun (p', _) => p' == pref).map fun (_, parCt) => s!"{parCt}.{last}"
  let structSubFields : List String :=
    (match rootName? with
      | some rn =>
        allRootInls.map (fun (a, _, _) => s!"{rn}.{a}") ++ subParentFields rn allRootSubs
      | none => []) ++
    pools.flatMap fun q =>
      let esn := q.ctx.elem
      (inlsOf esn).map (fun (a, _, _) => s!"{esn}.{a}") ++ subParentFields esn (subChainsOfPool esn)
  let expFieldSet : List String :=
    (regFields.map (·.2.2.2.2) ++ regAryFields.map (·.2.2.2.2) ++ regStrFields.map (·.2.2.2.2.2) ++ structSubFields).eraseDups
  let coveredCtypes : List CSubset.Ident :=
    (rootName?.toList ++
      pools.map (·.ctx.elem) ++
      taries.map (·.ctx.elem) ++
      allRootInls.map (·.2.2) ++
      allRootSubs.map (·.2) ++
      pools.flatMap fun q =>
        (inlsOf q.ctx.elem).map (·.2.2) ++ (subChainsOfPool q.ctx.elem).map (·.2)).eraseDups
  let allTpoolElems : List CSubset.Ident :=
    (allFields.filter fun (_, f) => f.reftype == .Tpool).map fun (_, f) => Dmmeta.mangle f.arg
  let poolExcls : List (String × String × String) :=
    (allFields.filter fun (_, f) => f.reftype == .Tpool).filterMap fun (c, f) =>
      let nm := fieldName c f
      if !expPoolsSet.contains nm then some ("pool", nm, "owner not reachable from root") else none
  let ixExcls : List (String × String × String) :=
    (allFields.filter fun (_, f) => isIxReftype f.reftype).filterMap fun (c, f) =>
      let nm := fieldName c f
      if expIxsSet.contains nm then none
      else if f.reftype == .Ptrary then
        some ("ix", nm, "Ptrary reftype has no VIx store contract")
      else if !allTpoolElems.contains (Dmmeta.mangle f.arg) then
        some ("ix", nm, s!"element {Dmmeta.mangle f.arg} is not stored in a Tpool")
      else
        some ("ix", nm, "index not exposed in storeCfg")
  let taryExcls : List (String × String × String) :=
    (allFields.filter fun (_, f) => f.reftype == .Tary).filterMap fun (c, f) =>
      let nm := fieldName c f
      if !expTarysSet.contains nm then some ("tary", nm, "owner not reachable from root") else none
  let ctypeReason (cn : CSubset.Ident) : String :=
    if allFields.any fun (_, f) => f.reftype == .Lary && Dmmeta.mangle f.arg == cn then
      "stored only in Lary (no Lary store contract)"
    else if allFields.any fun (_, f) => f.reftype == .Opt && Dmmeta.mangle f.arg == cn then
      "stored only inside Opt field (no Opt store contract)"
    else if allFields.any fun (_, f) => f.reftype == .Delptr && Dmmeta.mangle f.arg == cn then
      "owned only via Delptr (no Delptr store contract)"
    else if taries.any fun ix =>
        match ctypeOf d ix.ctx.elem with
        | some tc => tc.fields.any fun f => (f.reftype == .Val || f.reftype == .Base) && Dmmeta.mangle f.arg == cn
        | none => false then
      "embedded inside Tary element (Tary field access supports scalar leaves only)"
    else if allTpoolElems.contains cn then
      "owner pool not reachable from root"
    else
      "ctype not stored in any covered container"
  let fieldReason (c : Dmmeta.Ctype) (f : Dmmeta.Field) : String :=
    let cn := Dmmeta.mangle c.name
    match f.reftype with
    | .Upptr | .Ptr =>
      let tgt := Dmmeta.mangle f.arg
      if rootName? == some tgt then
        s!"pointer to root global {tgt} (addressed implicitly by root operations)"
      else
        s!"pointer to non-pool {tgt} (reachable via owner and path/index)"
    | .Smallstr =>
      match d.smallstr? c.name f.name with
      | some (n, .rpascal, _, _) =>
        if n ≥ 256 then "rpascal Smallstr capacity >= 256"
        else "Smallstr on non-pool ctype (store str ops require pool row)"
      | some _ => "Smallstr is not rpascal (padded Smallstr has no store operations)"
      | none => "Smallstr missing dmmeta.smallstr"
    | .Lary => "Lary reftype has no store contract"
    | .Inlary =>
      if ((d.find? f.arg).bind Dmmeta.Ctype.scalar).isSome then
        "scalar Inlary has no store contract"
      else "Inlary not exposed as Own target"
    | .Val | .Pkey =>
      if (d.attr? .substr c.name f.name).isSome then
        "virtual substr field (no struct storage)"
      else if ((d.find? f.arg).bind Dmmeta.Ctype.scalar).isNone then
        if taries.any (fun ix => ix.ctx.elem == cn) then
          "non-scalar field inside Tary element (Tary supports scalar leaves only)"
        else "non-scalar Val field not reachable as Own target"
      else "Val field not stored as plain scalar in C struct"
    | .Bitfld => "Bitfld reftype has no store contract"
    | .Charset => "Charset reftype has no store contract"
    | .Alias => "Alias reftype is a virtual alias (no struct storage)"
    | .Delptr => "Delptr reftype has no store contract"
    | .Varlen => "Varlen reftype has no store contract"
    | .Fbuf => "Fbuf reftype has no store contract"
    | .Ufind => "Ufind reftype has no store contract"
    | .Opt => "Opt reftype has no store contract"
    | rt => s!"{rt.name} reftype has no store contract"
  let mut fieldAndCtypeExcls : List (String × String × String) := []
  for c in d.ctypes do
    let cn := Dmmeta.mangle c.name
    let cFlds := c.fields.filter fun f => !isContainerReftype f.reftype
    if !cFlds.isEmpty then
      let anyExp := cFlds.any fun f => expFieldSet.contains (fieldName c f)
      if !anyExp && !coveredCtypes.contains cn then
        fieldAndCtypeExcls := fieldAndCtypeExcls ++ [("ctype", cn, ctypeReason cn)]
      else
        for f in cFlds do
          let nm := fieldName c f
          if !expFieldSet.contains nm then
            fieldAndCtypeExcls := fieldAndCtypeExcls ++ [("field", nm, fieldReason c f)]
  let storeExcls : List (String × String × String) :=
    poolExcls ++ ixExcls ++ taryExcls ++ fieldAndCtypeExcls
  let exclStr : String :=
    if storeExcls.isEmpty then "[]"
    else "[\n    " ++ ",\n    ".intercalate (storeExcls.map fun (cat, nm, why) =>
      s!"({cat.quote}, {nm.quote}, {why.quote})") ++ "\n  ]"
  out := out ++ s!"/-- Pools (`Tpool`) declared by `{stem}.ssim`. -/
def storeDeclaredPools : List String := {strs declPools}

/-- Indexes (`Llist`/`Rbtree`/`Thash`/`Bheap`/`Atree`/`Ptrary`) declared by `{stem}.ssim`. -/
def storeDeclaredIxs : List String := {strs declIxs}

/-- Dynamic arrays (`Tary`) declared by `{stem}.ssim`. -/
def storeDeclaredTarys : List String := {strs declTarys}

/-- Non-container fields (`Val`/`Pkey`/`Upptr`/`Ptr`/`Smallstr`/`Inlary`/`Lary`/etc.) declared by `{stem}.ssim`. -/
def storeDeclaredFields : List String := {strs declFields}

/-- Declared pools, indexes, `Tary`s, ctypes, or fields omitted from `storeCfg`, with reasons. -/
def storeExclusions : List (String × String × String) := {exclStr}

/-- Kernel-checked store coverage: every declared pool, index, `Tary`, and non-container
field is either exposed by `storeCfg`/`view` or listed in `storeExclusions` with a
non-empty reason. -/
theorem store_coverage_complete :
    storeCoverageOk view storeCfg storeDeclaredPools storeDeclaredIxs storeDeclaredTarys storeDeclaredFields storeExclusions = true := by
  decide

/-- Decidable check that `program`'s zero-initialised root global satisfies the
start-state representation obligations of `view`. -/
theorem view_startOk : view.startOkB = true := by
  decide

/-- Start-state coupling theorem for `{stem}`: the zero-initialised start memory of
`program` represents `startState view al` under `GAbs view`. -/
theorem store_start_gAbs (al : CSubset.Alloc := CSubset.Alloc.always)
    (host : CSubset.Host := CSubset.Host.none) :
    GAbs view (startMem program al host []) (startState view al) :=
  gAbs_startMem view storeBase_wf view_startOk al host []

/-- Start-state coupling theorem stated directly on `storeProg view storeCfg`. -/
theorem storeProg_start_gAbs (al : CSubset.Alloc := CSubset.Alloc.always)
    (host : CSubset.Host := CSubset.Host.none) :
    GAbs view (startMem (storeProg view storeCfg) al host []) (startState view al) :=
  gAbs_startMem_ext view rfl rfl storeBase_wf view_startOk al host []

/-- Well-formed start state of `{stem}` (`WfState view`), built from `store_start_gAbs`
and `gAbs_gWf` so `WfState view` is inhabited by the real program's start state. -/
def storeStart (al : CSubset.Alloc := CSubset.Alloc.always) : WfState view :=
  wfStartState view view_names.poolOrd storeBase_wf view_startOk al

/-- `storeStart al` is coupled by `GAbs view` to `startMem program al host []`. -/
theorem storeStart_gAbs (al : CSubset.Alloc := CSubset.Alloc.always)
    (host : CSubset.Host := CSubset.Host.none) :
    GAbs view (startMem program al host []) (storeStart al).1 :=
  store_start_gAbs al host

/-- The view of `storeStart al` is the empty database: no live or free rows in any
pool, every index empty with initial capacity `roomZ` (`0` for every growing index)
and no backing block, and every array empty with capacity `0`. -/
theorem storeStart_empty (al : CSubset.Alloc := CSubset.Alloc.always) :
    (storeStart al).view = view.emptyAt view.rootFieldZeroAt ∧
    (∀ t o, (storeStart al).view.live t o = [] ∧ (storeStart al).view.free t o = []) ∧
    (∀ t, view.allLive (storeStart al).view t = []) ∧
    (∀ k o, (storeStart al).view.ix k o = [] ∧
      (storeStart al).view.cap k o = (view.ix k).roomZ ∧
      ((view.ix k).noGrow = false → (storeStart al).view.cap k o = 0) ∧
      (storeStart al).view.iblk k o = none) ∧
    (∀ c o, (storeStart al).view.ary c o = [] ∧
      (storeStart al).view.ablk c o = none ∧
      (storeStart al).view.amax c o = 0) :=
  startState_empty view view_startOk al

end Generated.{stem}
"
  return out

/-- Typed value fields of a ctype: `(fieldName, leanType, encodeFn, decodeFn)`. -/
def typedValFields (d : Dmmeta.Db) (poolElems : List CSubset.Ident) (e : CSubset.Ident) :
    List (CSubset.Ident × String × String × String) :=
  match ctypeOf d e with
  | none => []
  | some c =>
    c.fields.filterMap fun f =>
      let fn := Dmmeta.mangle f.name
      if f.reftype == .Val || f.reftype == .Pkey then
        match (d.find? f.arg).bind Dmmeta.Ctype.scalar with
        | some .u8 => some (fn, "UInt8", "Value.u8", "decU8")
        | some .u32 => some (fn, "UInt32", "Value.u32", "decU32")
        | some .u64 => some (fn, "UInt64", "Value.u64", "decU64")
        | some .bool => some (fn, "Bool", "Value.bool", "decBool")
        | none => none
      else if f.reftype == .Upptr || f.reftype == .Ptr then
        let tgt := Dmmeta.mangle f.arg
        let ptrTy := if poolElems.contains tgt then s!"Option {tgt}Id" else "Option Nat"
        some (fn, ptrTy, "encR", "decPtr")
      else none

/-- **The schema's typed model file**: typed row handles (`<Row>Id`), typed row
records (`<Row>Row`), typed field get/set lenses, pure index operations
(`ix_*`, `ins_*`, `rem_*`, `find_*`), algebraic laws per index kind stated over
the typed getters, and one named `callAt` spec per generated C function. -/
def modelFile (stem pre : String) (d : Dmmeta.Db) (ixs : List Indexed) : String := Id.run do
  let M := modName stem
  let poolPairs := discoverPools d ixs
  let pools := poolPairs.map (·.1)
  let poolOf (e : CSubset.Ident) : Option Nat := (pools.zipIdx.find? (fun (q, _) => q.ctx.elem == e)).map (·.2)
  let ownOf (ix : Indexed) : Option DiscOwn := resolveOwn d ixs pools ix
  let vixs := ixs.filter (fun ix => hasIxSpec d ix && (ownOf ix).isSome && (poolOf ix.ctx.elem).isSome)
  let mut out := s!"import {pre}.{M}View
import Amcc.View.Laws

/-!
# `{stem}`: typed model, algebraic laws, and named `callAt` specs

Generated by AMCC. Do not edit.

Builds on `{M}View` (`Amcc/View/Laws.lean`) to provide:
1. Typed row handles (`<Row>Id`), row records (`<Row>Row`), getters (`get<Row>`), and setters (`set<Row>_<fld>`) with `@[simp]` lens laws;
2. Pure index operations (`ix_*`, `ins_*`, `rem_*`, `find_*`) and their algebraic laws (`find_*_ins_same`, `find_*_ins_other`, `find_*_rem_same`, `find_*_rem_other`, frame laws) stated directly over the typed getters;
3. One turnkey `callAt` theorem (`*_spec`) per generated C function.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Generated.{stem}

open CSubset Amcc.Logic Amcc.Gen Amcc.View Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)

/-- The abstract database state of `{stem}`. -/
abbrev Db := State view.np view.ni

"
  let poolElems := (pools.map (·.ctx.elem)).eraseDups
  let nonEmptyElems := poolElems.filter (fun e => !(typedValFields d poolElems e).isEmpty)
  out := out ++ "/-! ## 1. Typed row handles, row records, field lenses, and pool specs -/\n\n"
  for e in poolElems do
    out := out ++ s!"/-- Typed row handle for `{e}` (`p_{e}`). -/\nabbrev {e}Id := Nat\n\n"
  for e in nonEmptyElems do
    let flds := typedValFields d poolElems e
    out := out ++ s!"/-- Typed row record for `{e}` (`p_{e}`). -/\nstructure {e}Row where\n"
    for (fn, tyStr, _, _) in flds do
      out := out ++ s!"  {fn} : {tyStr}\n"
    out := out ++ "  deriving DecidableEq, Repr\n\n"
    out := out ++ s!"/-- Read `{e}` row `b` from the database `s`. -/\ndef get{e} (s : Db) (b : {e}Id) : {e}Row where\n"
    for (fn, _, _, decFn) in flds do
      out := out ++ s!"  {fn} := {decFn} (s.val (.row b) {fn.quote})\n"
    out := out ++ s!"
@[simp] theorem get{e}_setIx (s : Db) (k : Fin view.ni) (o : Obj) (l : List Nat) (b : {e}Id) :
    get{e} (s.setIx k o l) b = get{e} s b := rfl

@[simp] theorem get{e}_dealloc (s : Db) (t : Fin view.np) (b0 : Nat) (b : {e}Id) :
    get{e} (view.dealloc s t b0) b = get{e} s b := rfl

@[simp] theorem get{e}_alloc_other (s : Db) (t : Fin view.np) \{b0 : Nat} \{b : {e}Id} (h : b ≠ b0) :
    get{e} (view.alloc s t b0) b = get{e} s b := by
  simp only [get{e}, VSch.alloc_val_row_other _ _ h]

"
    for (fn, tyStr, encFn, _) in flds do
      let selfTac :=
        if tyStr.startsWith "Option " then s!"cases x <;> (simp only [get{e}, set{e}_{fn}, State.setVal_same]; rfl)"
        else s!"simp only [get{e}, set{e}_{fn}, State.setVal_same]; rfl"
      out := out ++ s!"/-- Set field `{fn}` of `{e}` row `b` in the database `s`. -/
def set{e}_{fn} (s : Db) (b : {e}Id) (x : {tyStr}) : Db :=
  s.setVal (.row b) {fn.quote} ({encFn} x)

@[simp] theorem get{e}_set{e}_{fn}_self (s : Db) (b : {e}Id) (x : {tyStr}) :
    get{e} (set{e}_{fn} s b x) b = \{ get{e} s b with {fn} := x } := by
  {selfTac}

@[simp] theorem get{e}_set{e}_{fn}_other (s : Db) \{b b' : {e}Id} (h : b' ≠ b) (x : {tyStr}) :
    get{e} (set{e}_{fn} s b x) b' = get{e} s b' := by
  simp only [get{e}, set{e}_{fn}, State.setVal_row_ne _ h]

@[simp] theorem set{e}_{fn}_live (s : Db) (b : {e}Id) (x : {tyStr}) :
    (set{e}_{fn} s b x).live = s.live := rfl

@[simp] theorem set{e}_{fn}_free (s : Db) (b : {e}Id) (x : {tyStr}) :
    (set{e}_{fn} s b x).free = s.free := rfl

@[simp] theorem set{e}_{fn}_ix (s : Db) (b : {e}Id) (x : {tyStr}) :
    (set{e}_{fn} s b x).ix = s.ix := rfl

@[simp] theorem set{e}_{fn}_cap (s : Db) (b : {e}Id) (x : {tyStr}) :
    (set{e}_{fn} s b x).cap = s.cap := rfl

"
  for e1 in nonEmptyElems do
    let flds1 := typedValFields d poolElems e1
    for e2 in nonEmptyElems do
      if e1 != e2 then
        let flds2 := typedValFields d poolElems e2
        for (fn, tyStr, _, _) in flds1 do
          if !flds2.any (fun x => x.1 == fn) then
            out := out ++ s!"@[simp] theorem get{e2}_set{e1}_{fn} (s : Db) (b : {e1}Id) (b' : {e2}Id) (x : {tyStr}) :
    get{e2} (set{e1}_{fn} s b x) b' = get{e2} s b' := by
  simp only [get{e2}, set{e1}_{fn}, State.setVal_any]; rfl

"
          else
            out := out ++ s!"@[simp] theorem get{e2}_set{e1}_{fn}_other (s : Db) \{b : {e1}Id} \{b' : {e2}Id} (h : b' ≠ b) (x : {tyStr}) :
    get{e2} (set{e1}_{fn} s b x) b' = get{e2} s b' := by
  simp only [get{e2}, set{e1}_{fn}, State.setVal_row_ne _ h]

"
  for (q, ow) in poolPairs do
    if ow == .root then
      let pt := tag q
      let e := q.ctx.elem
      out := out ++ s!"/-- `{pt}_Alloc`: allocate row `b` from the free list of `p_{e}`. -/
theorem {pt}_Alloc_spec \{m : Mem} \{s : Db} (hA : view.Abs m s)
    \{b : {e}Id} \{rest : List {e}Id} (hf : s.free p_{e} (.glob view.g) = b :: rest) (d : Nat) :
    ∃ m', callAt program (d + 1) m \"{pt}_Alloc\" [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ view.allLive s t') ∧ view.Abs m' (view.alloc s p_{e} b) :=
  pool_alloc_callAt view_names view_zero hA (t := p_{e}) hf {pt}_lk_AllocMaybe {pt}_lk_Alloc {pt}_zok d

"
  out := out ++ "/-! ## 2. Index model operations, algebraic laws, and named `callAt` specs -/\n\n"
  let ownerMeta (ix : Indexed) : Option (String × String × String × String × String × String × String) :=
    let t := tag ix
    match ownOf ix with
    | none => none
    | some .root =>
      some ("", "", "(.glob view.g)", "", s!"(rfl : view.Owner s i_{t} (.glob view.g))", "([] : List Value)", "root")
    | some (.rootInl f n) =>
      some (" (idx : UInt32)", " idx",
        s!"(.inl (.glob view.g) {f.quote} idx.toNat)",
        s!" \{idx : UInt32} (hidx : idx.toNat < {n})",
        s!"(⟨idx.toNat, hidx, rfl⟩ : view.Owner s i_{t} (.inl (.glob view.g) {f.quote} idx.toNat))",
        s!"[.ptr (Obj.inl (.glob view.g) {f.quote} idx.toNat).path]", "rootInl")
    | some (.rootSub f fs) =>
      some ("", "",
        s!"(.sub (.glob view.g) {f.quote} {strs fs})", "",
        s!"(rfl : view.Owner s i_{t} (.sub (.glob view.g) {f.quote} {strs fs}))",
        s!"[.ptr (Obj.sub (.glob view.g) {f.quote} {strs fs}).path]", "rootSub")
    | some (.rows _ owner) =>
      let ownId := s!"{owner}Id"
      some (s!" (ob : {ownId})", " ob", "(.row ob)",
        s!" \{ob : {ownId}} (ho : ob ∈ view.allLive s p_{owner})",
        s!"(⟨ob, ho, rfl⟩ : view.Owner s i_{t} (.row ob))",
        "[.ptr (rowP ob)]", "rows")
    | some (.inl _ owner f n) =>
      let ownId := s!"{owner}Id"
      some (s!" (ob : {ownId}) (idx : UInt32)", " ob idx",
        s!"(.inl (.blk ob) {f.quote} idx.toNat)",
        s!" \{ob : {ownId}} \{idx : UInt32} (ho : ob ∈ view.allLive s p_{owner}) (hidx : idx.toNat < {n})",
        s!"(⟨ob, ho, idx.toNat, hidx, rfl⟩ : view.Owner s i_{t} (.inl (.blk ob) {f.quote} idx.toNat))",
        s!"[.ptr (Obj.inl (.blk ob) {f.quote} idx.toNat).path]", "inl")
    | some (.sub _ owner f fs) =>
      let ownId := s!"{owner}Id"
      some (s!" (ob : {ownId})", " ob",
        s!"(.sub (.blk ob) {f.quote} {strs fs})",
        s!" \{ob : {ownId}} (ho : ob ∈ view.allLive s p_{owner})",
        s!"(⟨ob, ho, rfl⟩ : view.Owner s i_{t} (.sub (.blk ob) {f.quote} {strs fs}))",
        s!"[.ptr (Obj.sub (.blk ob) {f.quote} {strs fs}).path]", "sub")
  for ix in vixs do
    let t := tag ix
    let elem := ix.ctx.elem
    let elemId := s!"{elem}Id"
    if let some (ownParams, ownArgs, ownObj, ownHyps, ownProof, ownCallArgs, ownKind) := ownerMeta ix then
      let (rbKeyFld, rbKeyTy) := sortKey d ix
      let insRhs :=
        if ix.field.reftype == .Llist then s!"ix_{t} s{ownArgs} ++ [b]"
        else if ix.field.reftype == .Rbtree && rbKeyTy == .u64 then s!"Rbtree.Side.insertBy (fun r => ((get{elem} s r).{rbKeyFld}).toNat) true b (ix_{t} s{ownArgs})"
        else if ix.field.reftype == .Rbtree then s!"Rbtree.Side.insertBy (view.key s i_{t} ∘ rowP) true b (ix_{t} s{ownArgs})"
        else s!"b :: ix_{t} s{ownArgs}"
      let insSelfTac :=
        if ix.field.reftype == .Rbtree && rbKeyTy == .u64 then
          s!"have hk : (view.key s i_{t} ∘ rowP) = (fun r => ((get{elem} s r).{rbKeyFld}).toNat) := by\n    funext r; exact (toNat_decU64 (s.val (.row r) {rbKeyFld.quote})).symm\n  simp [ix_{t}, ins_{t}]; rw [← hk]; rfl"
        else s!"simp [ix_{t}, ins_{t}]; rfl"
      let callArgsWith (arg : String) : String :=
        if ownKind == "root" then s!"[{arg}]"
        else s!"({ownCallArgs} ++ [{arg}])"
      out := out ++ s!"/-! ### `{ix.ownerName}.{ix.field.name}` (`{ix.field.reftype.name}`) -/

/-- Rows currently in `{ix.ownerName}.{ix.field.name}`. -/
def ix_{t} (s : Db){ownParams} : List {elemId} :=
  s.ix i_{t} {ownObj}

/-- Pure model insert of row `b` into `{ix.ownerName}.{ix.field.name}`. -/
def ins_{t} (s : Db){ownParams} (b : {elemId}) : Db :=
  s.setIx i_{t} {ownObj} ((view.ix i_{t}).insN (view.key s i_{t}) (ix_{t} s{ownArgs}) b)

/-- Pure model remove of row `b` from `{ix.ownerName}.{ix.field.name}`. -/
def rem_{t} (s : Db){ownParams} (b : {elemId}) : Db :=
  s.setIx i_{t} {ownObj} ((ix_{t} s{ownArgs}).erase b)

@[simp] theorem ix_{t}_ins_self (s : Db){ownParams} (b : {elemId}) :
    ix_{t} (ins_{t} s{ownArgs} b){ownArgs} = {insRhs} := by
  {insSelfTac}

@[simp] theorem ix_{t}_rem_self (s : Db){ownParams} (b : {elemId}) :
    ix_{t} (rem_{t} s{ownArgs} b){ownArgs} = (ix_{t} s{ownArgs}).erase b := by
  simp [ix_{t}, rem_{t}]

theorem mem_ins_{t} (s : Db){ownParams} (b r : {elemId}) :
    r ∈ ix_{t} (ins_{t} s{ownArgs} b){ownArgs} ↔ r = b ∨ r ∈ ix_{t} s{ownArgs} := by
  simpa [ix_{t}, ins_{t}] using view.mem_insN i_{t} (view.key s i_{t}) (ix_{t} s{ownArgs}) b r

@[simp] theorem ins_{t}_live (s : Db){ownParams} (b : {elemId}) :
    (ins_{t} s{ownArgs} b).live = s.live := rfl

@[simp] theorem rem_{t}_live (s : Db){ownParams} (b : {elemId}) :
    (rem_{t} s{ownArgs} b).live = s.live := rfl

@[simp] theorem ins_{t}_val (s : Db){ownParams} (b : {elemId}) :
    (ins_{t} s{ownArgs} b).val = s.val := rfl

@[simp] theorem rem_{t}_val (s : Db){ownParams} (b : {elemId}) :
    (rem_{t} s{ownArgs} b).val = s.val := rfl

@[simp] theorem key_ins_{t} (s : Db){ownParams} (b : {elemId}) (k : Fin view.ni) :
    view.key (ins_{t} s{ownArgs} b) k = view.key s k := rfl

@[simp] theorem key_rem_{t} (s : Db){ownParams} (b : {elemId}) (k : Fin view.ni) :
    view.key (rem_{t} s{ownArgs} b) k = view.key s k := rfl

"
      if ownKind == "rows" then
        let ownId := s!"{ix.ctx.owner}Id"
        out := out ++ s!"@[simp] theorem ix_{t}_ins_other_owner (s : Db) \{ob ob' : {ownId}} (h : ob' ≠ ob) (b : {elemId}) :
    ix_{t} (ins_{t} s ob b) ob' = ix_{t} s ob' := by
  simp [ix_{t}, ins_{t}, h]

@[simp] theorem ix_{t}_rem_other_owner (s : Db) \{ob ob' : {ownId}} (h : ob' ≠ ob) (b : {elemId}) :
    ix_{t} (rem_{t} s ob b) ob' = ix_{t} s ob' := by
  simp [ix_{t}, rem_{t}, h]

"
      for e in nonEmptyElems do
        out := out ++ s!"@[simp] theorem get{e}_ins_{t} (s : Db){ownParams} (b : {elemId}) (r : {e}Id) :
    get{e} (ins_{t} s{ownArgs} b) r = get{e} s r := rfl

@[simp] theorem get{e}_rem_{t} (s : Db){ownParams} (b : {elemId}) (r : {e}Id) :
    get{e} (rem_{t} s{ownArgs} b) r = get{e} s r := rfl

"
      if ix.field.reftype == .Llist then
        out := out ++ s!"theorem first_{t}_ins_nil (s : Db){ownParams} (b : {elemId}) (h : ix_{t} s{ownArgs} = []) :
    (ix_{t} (ins_{t} s{ownArgs} b){ownArgs}).head? = some b := by
  simp [ix_{t}_ins_self, h]

theorem first_{t}_ins_ne_nil (s : Db){ownParams} (b : {elemId}) (h : ix_{t} s{ownArgs} ≠ []) :
    (ix_{t} (ins_{t} s{ownArgs} b){ownArgs}).head? = (ix_{t} s{ownArgs}).head? := by
  rw [ix_{t}_ins_self]; exact llist_head?_insert_of_ne_nil h b

/-- `{t}_First`: return the head of `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_First_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps} (d : Nat) :
    callAt program d m \"{t}_First\" {ownCallArgs} =
      .ok (m, some (encR (ix_{t} s{ownArgs}).head?)) :=
  llist_first_callAt view_names (k := i_{t}) {ownProof} d (fun _ _ _ _ h => h) {t}_lk_First hA

/-- `{t}_Next`: return the row after `b` in `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_Next_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    callAt program d m \"{t}_Next\" [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (ix_{t} s{ownArgs}) b))) :=
  llist_next_callAt view_names (k := i_{t}) {ownProof} d (fun _ _ _ _ h => h) {t}_lk_Next hb hA

/-- `{t}_Insert`: append row `b` to `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Insert_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ view.allLive s p_{elem}) (hout : ∀ o', b ∉ s.ix i_{t} o')
    (hlen : (ix_{t} s{ownArgs}).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt program (d + 0) m \"{t}_Insert\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (ins_{t} s{ownArgs} b) :=
  ix_insert_const_callAt view_names hA (k := i_{t}) {ownProof} hb hout trivial rfl hlen d

/-- `{t}_Remove`: remove row `b` from `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Remove_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    ∃ m', callAt program (d + 0) m \"{t}_Remove\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (rem_{t} s{ownArgs} b) :=
  ix_remove_callAt view_names hA (k := i_{t}) {ownProof} hb d

"
      else if ix.field.reftype == .Rbtree && rbKeyTy == .u64 then
        let kf := rbKeyFld
        out := out ++ s!"@[simp] theorem key_{t}_eq (s : Db) (b : {elemId}) :
    view.key s i_{t} (rowP b) = ((get{elem} s b).{kf}).toNat :=
  (toNat_decU64 (s.val (.row b) {kf.quote})).symm

/-- Pure model lookup in `{ix.ownerName}.{ix.field.name}` for key `k`. -/
def find_{t} (s : Db){ownParams} (k : UInt64) : Option {elemId} :=
  (ix_{t} s{ownArgs}).find? (fun b => (get{elem} s b).{kf} == k)

theorem find_{t}_ins_same (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} = k)
    (hno : ∀ r ∈ ix_{t} s{ownArgs}, (get{elem} s r).{kf} ≠ k) :
    find_{t} (ins_{t} s{ownArgs} b){ownArgs} k = some b := by
  unfold find_{t}; rw [ix_{t}_ins_self]; simp only [get{elem}_ins_{t}]
  exact find?_insertBy_u64_same (fun r => (get{elem} s r).{kf}) hb hno

theorem find_{t}_ins_other (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} ≠ k) :
    find_{t} (ins_{t} s{ownArgs} b){ownArgs} k = find_{t} s{ownArgs} k := by
  unfold find_{t}; rw [ix_{t}_ins_self]; simp only [get{elem}_ins_{t}]
  exact find?_insertBy_u64_other (fun r => (get{elem} s r).{kf}) hb (ix_{t} s{ownArgs})

theorem find_{t}_rem_other (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} ≠ k) :
    find_{t} (rem_{t} s{ownArgs} b){ownArgs} k = find_{t} s{ownArgs} k := by
  unfold find_{t}; rw [ix_{t}_rem_self]; simp only [get{elem}_rem_{t}]
  exact find?_erase_of_false (P := fun r => (get{elem} s r).{kf} == k) (beq_false_of_ne hb) (ix_{t} s{ownArgs})

theorem find_{t}_rem_same (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hnd : (ix_{t} s{ownArgs}).Nodup)
    (huniq : ∀ r ∈ ix_{t} s{ownArgs}, (get{elem} s r).{kf} = k → r = b) :
    find_{t} (rem_{t} s{ownArgs} b){ownArgs} k = none := by
  unfold find_{t}; rw [ix_{t}_rem_self]; simp only [get{elem}_rem_{t}, List.find?_eq_none]
  intro r hr hk
  have hrb := huniq r (List.mem_of_mem_erase hr) (beq_iff_eq.mp hk)
  subst hrb
  exact List.Nodup.not_mem_erase hnd hr

theorem sorted_{t}_ins (s : Db){ownParams} (b : {elemId})
    (h : (ix_{t} s{ownArgs}).Pairwise (fun a c => (get{elem} s a).{kf} ≤ (get{elem} s c).{kf})) :
    (ix_{t} (ins_{t} s{ownArgs} b){ownArgs}).Pairwise
      (fun a c => (get{elem} (ins_{t} s{ownArgs} b) a).{kf} ≤ (get{elem} (ins_{t} s{ownArgs} b) c).{kf}) := by
  rw [ix_{t}_ins_self]; simp only [get{elem}_ins_{t}]
  exact insertBy_u64_sorted (fun r => (get{elem} s r).{kf}) b h

/-- `{t}_First`: return the minimum-key row of `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_First_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps} (d : Nat) :
    callAt program d m \"{t}_First\" {ownCallArgs} =
      .ok (m, some (encR (ix_{t} s{ownArgs}).head?)) :=
  rbtree_first_callAt view_names (k := i_{t}) {ownProof} d (t := tr_{t}) rfl (fun _ _ _ _ h => h) {t}_lk_First hA

/-- `{t}_Next`: return the next row after `b` in `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_Next_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    callAt program d m \"{t}_Next\" [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (ix_{t} s{ownArgs}) b))) :=
  rbtree_next_callAt view_names (k := i_{t}) {ownProof} d (t := tr_{t}) rfl (fun _ _ _ _ h => h) {t}_lk_Next hb hA

/-- `{t}_Find`: look up key `k` in `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_Find_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    (k : UInt64) (d : Nat) :
    callAt program (d + 1) m \"{t}_Find\" {callArgsWith ".u64 k"} =
      .ok (m, some (encR (find_{t} s{ownArgs} k))) :=
  rbtree_find_u64_callAt view_names (k := i_{t}) {ownProof} d (t := tr_{t}) rfl rfl
    (key_{t}_eq s) (fun _ _ _ _ h => h) {t}_valid {t}_names {t}_lk_Find k hA

/-- `{t}_Insert`: ordered insert of row `b` into `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Insert_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ view.allLive s p_{elem}) (hout : ∀ o', b ∉ s.ix i_{t} o')
    (hlen : (ix_{t} s{ownArgs}).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt program (d + 3) m \"{t}_Insert\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (ins_{t} s{ownArgs} b) :=
  ix_insert_const_callAt view_names hA (k := i_{t}) {ownProof} hb hout trivial rfl hlen d

/-- `{t}_Remove`: remove row `b` from `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Remove_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    ∃ m', callAt program (d + 4) m \"{t}_Remove\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (rem_{t} s{ownArgs} b) :=
  ix_remove_callAt view_names hA (k := i_{t}) {ownProof} hb d

"
      else if ix.field.reftype == .Rbtree then
        out := out ++ s!"/-- `{t}_First`: return the minimum-key row of `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_First_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps} (d : Nat) :
    callAt program d m \"{t}_First\" {ownCallArgs} =
      .ok (m, some (encR (ix_{t} s{ownArgs}).head?)) :=
  rbtree_first_callAt view_names (k := i_{t}) {ownProof} d (t := tr_{t}) rfl (fun _ _ _ _ h => h) {t}_lk_First hA

/-- `{t}_Next`: return the next row after `b` in `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_Next_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    callAt program d m \"{t}_Next\" [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (ix_{t} s{ownArgs}) b))) :=
  rbtree_next_callAt view_names (k := i_{t}) {ownProof} d (t := tr_{t}) rfl (fun _ _ _ _ h => h) {t}_lk_Next hb hA

/-- `{t}_Insert`: ordered insert of row `b` into `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Insert_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ view.allLive s p_{elem}) (hout : ∀ o', b ∉ s.ix i_{t} o')
    (hlen : (ix_{t} s{ownArgs}).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt program (d + 3) m \"{t}_Insert\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (ins_{t} s{ownArgs} b) :=
  ix_insert_const_callAt view_names hA (k := i_{t}) {ownProof} hb hout trivial rfl hlen d

/-- `{t}_Remove`: remove row `b` from `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Remove_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    ∃ m', callAt program (d + 4) m \"{t}_Remove\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (rem_{t} s{ownArgs} b) :=
  ix_remove_callAt view_names hA (k := i_{t}) {ownProof} hb d

"
      else if ix.field.reftype == .Thash && (hashKey d ix).2 == .u64 && !isGHash d ix then
        -- the view's hash lemmas (`thash_find_u64_callAt`, `thash_fit_u64`) are for
        -- `u64` keys; other keys get no model section yet
        let (kf, _) := hashKey d ix
        let hDef := if ix.openHash then s!"oh_{t}" else s!"th_{t}"
        let findU64Lem := if ix.openHash then "ohash_find_u64_callAt" else "thash_find_u64_callAt"
        let fitU64Lem := if ix.openHash then "ohash_fit_u64" else "thash_fit_u64"
        out := out ++ s!"/-- Pure model lookup in `{ix.ownerName}.{ix.field.name}` for key `k`. -/
def find_{t} (s : Db){ownParams} (k : UInt64) : Option {elemId} :=
  (ix_{t} s{ownArgs}).find? (fun b => (get{elem} s b).{kf} == k)

@[simp] theorem find_{t}_ins_key (s : Db){ownParams} (b : {elemId}) :
    find_{t} (ins_{t} s{ownArgs} b){ownArgs} (get{elem} s b).{kf} = some b := by
  simp [find_{t}, ix_{t}_ins_self]

theorem find_{t}_ins_same (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} = k) :
    find_{t} (ins_{t} s{ownArgs} b){ownArgs} k = some b := by
  simp [find_{t}, ix_{t}_ins_self, hb]

theorem find_{t}_ins_other (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} ≠ k) :
    find_{t} (ins_{t} s{ownArgs} b){ownArgs} k = find_{t} s{ownArgs} k := by
  have hne : ((get{elem} s b).{kf} == k) = false := beq_false_of_ne hb
  simp [find_{t}, ix_{t}_ins_self, hne]

theorem find_{t}_rem_other (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hb : (get{elem} s b).{kf} ≠ k) :
    find_{t} (rem_{t} s{ownArgs} b){ownArgs} k = find_{t} s{ownArgs} k := by
  unfold find_{t}; rw [ix_{t}_rem_self]; simp only [get{elem}_rem_{t}]
  exact find?_erase_of_false
    (P := fun r => (get{elem} s r).{kf} == k)
    (beq_false_of_ne hb) (ix_{t} s{ownArgs})

theorem find_{t}_rem_same (s : Db){ownParams} \{b : {elemId}} \{k : UInt64}
    (hnd : (ix_{t} s{ownArgs}).Nodup)
    (huniq : ∀ r ∈ ix_{t} s{ownArgs}, (get{elem} s r).{kf} = k → r = b) :
    find_{t} (rem_{t} s{ownArgs} b){ownArgs} k = none := by
  unfold find_{t}; rw [ix_{t}_rem_self]; simp only [get{elem}_rem_{t}, List.find?_eq_none]
  intro r hr hk
  have hrb := huniq r (List.mem_of_mem_erase hr) (beq_iff_eq.mp hk)
  subst hrb
  exact List.Nodup.not_mem_erase hnd hr

/-- `{t}_Find`: look up key `k` in `{ix.ownerName}.{ix.field.name}`, leaving memory unchanged. -/
theorem {t}_Find_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    (k : UInt64) (d : Nat) :
    callAt program (d + 1) m \"{t}_Find\" {callArgsWith ".u64 k"} =
      .ok (m, some (encR (find_{t} s{ownArgs} k))) :=
  {findU64Lem} view_names (k := i_{t}) {ownProof} d (t := {hDef}) rfl rfl (fun _ _ _ _ h => h)
    (by decide) {t}_lk_Find {t}_lk_Hash k hA

/-- `{t}_InsertMaybe`: insert row `b` with a fresh key into reserved `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_InsertMaybe_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ view.allLive s p_{elem}) (hout : ∀ o', b ∉ s.ix i_{t} o')
    (huniq : ∀ r ∈ ix_{t} s{ownArgs}, (get{elem} s r).{kf} ≠ (get{elem} s b).{kf})
    (hlen : (ix_{t} s{ownArgs}).length + 3 < 2 ^ 29)
    (hroom : (ix_{t} s{ownArgs}).length + 1 ≤ s.cap i_{t} {ownObj}) (d : Nat) :
    ∃ m', callAt program (d + 2) m \"{t}_InsertMaybe\" {callArgsWith ".ptr (rowP b)"} =
        .ok (m', some (.bool true)) ∧
      view.Abs m' (ins_{t} s{ownArgs} b) :=
  ix_insert_cap_callAt view_names hA (k := i_{t}) {ownProof} hb hout
    ({fitU64Lem} (V := view) (k := i_{t}) (t := {hDef}) {ownProof} rfl (fun _ _ _ _ h => h) hb (by decide) huniq hA) hlen hroom d

/-- `{t}_Remove`: remove row `b` from `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Remove_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    ∃ m', callAt program (d + 0) m \"{t}_Remove\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (rem_{t} s{ownArgs} b) :=
  ix_remove_callAt view_names hA (k := i_{t}) {ownProof} hb d

"
      else if ix.field.reftype == .Bheap then
        out := out ++ s!"/-- `{t}_Insert`: insert row `b` into reserved `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Insert_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ view.allLive s p_{elem}) (hout : ∀ o', b ∉ s.ix i_{t} o')
    (hlen : (ix_{t} s{ownArgs}).length + 3 < 2 ^ 29)
    (hroom : (ix_{t} s{ownArgs}).length + 1 ≤ s.cap i_{t} {ownObj}) (d : Nat) :
    ∃ m', callAt program (d + 1) m \"{t}_Insert\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (ins_{t} s{ownArgs} b) :=
  ix_insert_cap_callAt view_names hA (k := i_{t}) {ownProof} hb hout trivial hlen hroom d

/-- `{t}_Remove`: remove row `b` from `{ix.ownerName}.{ix.field.name}`. -/
theorem {t}_Remove_spec \{m : Mem} \{s : Db} (hA : view.Abs m s){ownHyps}
    \{b : {elemId}} (hb : b ∈ ix_{t} s{ownArgs}) (d : Nat) :
    ∃ m', callAt program (d + 1) m \"{t}_Remove\" {callArgsWith ".ptr (rowP b)"} = .ok (m', none) ∧
      view.Abs m' (rem_{t} s{ownArgs} b) :=
  ix_remove_callAt view_names hA (k := i_{t}) {ownProof} hb d

"
  for ix1 in vixs do
    let t1 := tag ix1
    let elemId1 := s!"{ix1.ctx.elem}Id"
    if let some (ownParams1, ownArgs1, _, _, _, _, _) := ownerMeta ix1 then
      for ix2 in vixs do
        let t2 := tag ix2
        if t1 != t2 then
          if let some (ownParams2, ownArgs2, _, _, _, _, _) := ownerMeta ix2 then
            let ownParams2Renamed := (ownParams2.replace "ob" "ob'").replace "idx" "idx'"
            let ownArgs2Renamed := (ownArgs2.replace "ob" "ob'").replace "idx" "idx'"
            out := out ++ s!"@[simp] theorem ix_{t2}_ins_{t1} (s : Db){ownParams1}{ownParams2Renamed} (b : {elemId1}) :
    ix_{t2} (ins_{t1} s{ownArgs1} b){ownArgs2Renamed} = ix_{t2} s{ownArgs2Renamed} := by
  simp only [ix_{t2}, ins_{t1}, State.setIx_any]; rfl

@[simp] theorem ix_{t2}_rem_{t1} (s : Db){ownParams1}{ownParams2Renamed} (b : {elemId1}) :
    ix_{t2} (rem_{t1} s{ownArgs1} b){ownArgs2Renamed} = ix_{t2} s{ownArgs2Renamed} := by
  simp only [ix_{t2}, rem_{t1}, State.setIx_any]; rfl

"
  out := out ++ s!"end Generated.{stem}\n"
  return out

/-! ## `cfmt` ctypes (card `ssim-read`) -/

/-- The Lean constant of a library function the ssim readers and printers call. -/
def libConst : String → String
  | "span_eq" => "Amcc.Gen.SpanLib.eqDef"
  | "span_find_byte" => "Amcc.Gen.SpanLib.findByteDef"
  | "span_parse_u64_ok" => "Amcc.Gen.SpanLib.parseU64OkDef"
  | "span_parse_u64" => "Amcc.Gen.SpanLib.parseU64Def"
  | "span_parse_i64_ok" => "Amcc.Gen.SpanLib.parseI64OkDef"
  | "span_parse_i64" => "Amcc.Gen.SpanLib.parseI64Def"
  | "ssim_skip_ws" => "Amcc.Gen.SsimLib.skipWsDef"
  | "ssim_find_ws" => "Amcc.Gen.SsimLib.findWsDef"
  | "ssim_find_unsafe" => "Amcc.Gen.SsimLib.findUnsafeDef"
  | "ssim_put_u64" => "Amcc.Gen.SsimLib.putU64Def"
  | "ssim_put_i64" => "Amcc.Gen.SsimLib.putI64Def"
  | "ssim_put_str" => "Amcc.Gen.SsimLib.putStrDef"
  | n => s!"(default : FunDef) /- {n} -/"

/-- A library function's memory-level call specification, if it has one. -/
def libSpec : String → String
  | "span_eq" => "Amcc.Gen.SpanLibMem.eq_mspec"
  | "span_find_byte" => "Amcc.Gen.SpanLibMem.findByte_mspec"
  | "span_parse_u64_ok" => "Amcc.Gen.SpanLibMem.parseU64Ok_mspec"
  | "span_parse_u64" => "Amcc.Gen.SpanLibMem.parseU64_mspec"
  | "span_parse_i64_ok" => "Amcc.Gen.SpanLibMem.parseI64Ok_mspec"
  | "span_parse_i64" => "Amcc.Gen.SpanLibMem.parseI64_mspec"
  | "ssim_skip_ws" => "Amcc.Gen.SsimLibProof.skipWs_mspec"
  | "ssim_find_ws" => "Amcc.Gen.SsimLibProof.findWs_mspec"
  | "ssim_find_unsafe" => "Amcc.Gen.SsimLibProof.findUnsafe_mspec"
  | "ssim_put_u64" => "Amcc.Gen.SsimPrint.putU64_spec"
  | "ssim_put_i64" => "Amcc.Gen.SsimPrint.putI64_spec"
  | "ssim_put_str" => "Amcc.Gen.SsimPrint.putStr_spec"
  | _ => ""

def isLibFun (n : String) : Bool :=
  (Amcc.Gen.SpanLib.defs ++ Amcc.Gen.SsimLib.defs).any (·.name == n)

/-- Every `cfmt` ctype: its C name, its tag, its readable fields. -/
def cfmtCtypes (d : Dmmeta.Db) : List (CSubset.Ident × List UInt8 × List Templates.Ssim.Fld) :=
  d.cfmts.filterMap fun cn =>
    match d.find? cn with
    | none => none
    | some c => (Templates.Ssim.fieldsOf d c).toOption.map (fun fs => (Dmmeta.mangle cn, cn.toUTF8.toList, fs))

/-- `obtain rfl | rfl | … := hf` over `n` alternatives. -/
def rflAlts (n : Nat) : String := " | ".intercalate (List.replicate (max n 1) "rfl")

/-- One `cfmt` ctype's section: the lookups, what every reader needs, and the
reader's call specifications and the requirement properties, instantiated. -/
def ssimSection (c : CSubset.Ident) (fs : List Templates.Ssim.Fld) : String := Id.run do
  let n := fs.length
  let memb := s!"simp only [fmt_{c}, List.mem_cons, List.not_mem_nil, or_false] at hf\n    obtain {rflAlts n} := hf"
  let mut out := s!"/-! ## `{c}` (`cfmt`): read and printed as one ssim line -/\n\n"
  out := out ++ s!"theorem {c}_lk_ReadStrptrMaybe : lookupFun program (Templates.Ssim.names \"{c}\").readStrptr =
    .ok (Templates.Ssim.readStrptrDef \"{c}\" tag_{c} fmt_{c}) := by rfl
theorem {c}_lk_ReadFieldMaybe : lookupFun program (Templates.Ssim.names \"{c}\").readField =
    .ok (Templates.Ssim.readFieldDef \"{c}\" fmt_{c}) := by rfl
theorem {c}_lk_Print : lookupFun program (Templates.Ssim.names \"{c}\").print =
    .ok (Templates.Ssim.printDef \"{c}\" tag_{c} fmt_{c}) := by rfl

/-- What every generated reader of `{c}` needs from `program`. -/
theorem {c}_readers : SsimProof.Readers program \"{c}\" fmt_{c} where
  lib := ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  field := by
    intro f hf
    {memb} <;> rfl
  str := by
    intro f hf N hk
    {memb} <;> (cases hk <;> exact ⟨by decide, by rfl⟩)
  names := by
    intro f hf
    {memb} <;> decide

theorem {c}_init : ∀ f ∈ fmt_{c}, ∀ N, f.kind = .str N →
    lookupFun program (Templates.Smallstr.names \"{c}\" f.c).init =
      .ok (Templates.Smallstr.initDef (Templates.Smallstr.names \"{c}\" f.c) \"{c}\") := by
  intro f hf N hk
  {memb.replace "\n    " "\n  "} <;> (cases hk <;> rfl)

theorem {c}_distinct : SsimProof.Distinct fmt_{c} := by unfold SsimProof.Distinct; decide

theorem {c}_fmtOk : SsimModel.FmtOk tag_{c} fmt_{c} := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem {c}_printers : SsimPrint.Printers program := ⟨by rfl, by rfl, by rfl, by rfl⟩

theorem {c}_maxLine : Templates.Ssim.maxLine tag_{c} fmt_{c} ≤ 1024 := by decide

"
  let thms : List (String × String) :=
    [ ("ReadStrptrMaybe", s!"@SsimProof.readStrptr_spec program d \"{c}\" tag_{c} fmt_{c} {c}_readers {c}_lk_ReadFieldMaybe {c}_lk_ReadStrptrMaybe {c}_init {c}_distinct (by decide)"),
      ("ReadFieldMaybe", s!"@SsimProof.readFieldMaybe_spec program d \"{c}\" fmt_{c} {c}_readers {c}_lk_ReadFieldMaybe {c}_distinct"),
      ("Print", s!"@SsimPrint.print_spec' program {c}_printers d \"{c}\" tag_{c} fmt_{c} {c}_lk_Print") ]
  for (nm, term) in thms do
    out := out ++ s!"/-- `{c}`: `SsimProof` for this ctype. -/
theorem {c}_{nm} (d : Nat) : type_of% ({term}) :=
  {term}

"
  -- card `ssim-arrays`: the theorem is named for the reader (a tail's is `C_f_ReadSsimMaybe`)
  for (f, i) in fs.zipIdx do
    let term := s!"@SsimProof.readField_spec program d {c}_readers.lib \"{c}\" (fmt_{c}[{i}]'(by decide)) ({c}_readers.field _ (List.getElem_mem _)) ({c}_readers.str _ (List.getElem_mem _))"
    out := out ++ s!"/-- `{c}.{String.fromUTF8! ⟨f.name.toArray⟩}`: `SsimProof.readField_spec`. -/
theorem {Templates.Ssim.fieldReadName c f} (d : Nat) : type_of% ({term}) :=
  {term}

"
  let reqs : List (String × String) :=
    [ ("RoundTrip", s!"@SsimModel.read_print tag_{c} fmt_{c} {c}_fmtOk"),
      ("BadTag", s!"@SsimModel.read_badtag tag_{c} {c}_fmtOk.tag_ne fmt_{c}"),
      ("Reject", s!"@SsimModel.read_reject tag_{c} {c}_fmtOk.tag_ne fmt_{c}"),
      ("Perm", s!"@SsimModel.read_perm tag_{c} {c}_fmtOk.tag_ne fmt_{c}"),
      ("Missing", s!"@SsimModel.read_missing tag_{c} {c}_fmtOk.tag_ne fmt_{c}"),
      ("PrintNone", s!"@SsimModel.print_none_iff tag_{c} fmt_{c}") ]
  for (nm, term) in reqs do
    out := out ++ s!"/-- `{c}`: `SsimModel` (requirement) for this ctype. -/
theorem {c}_{nm} : type_of% ({term}) :=
  {term}

"
  return out

/-! ### card `cascdel` -/

/-- The indexes whose `Cascdel` is emitted, with the `Delete` it calls. -/
def cascdelIxs (d : Dmmeta.Db) (ixs : List Indexed) : List (Indexed × Ident) :=
  (cascdels d ixs).filter (fun (ix, del) => (cascdelDef ix del).isSome)

/-- A `Cascdel`'s definition, as text. -/
def cascdelTerm (ix : Indexed) (del : Ident) : String :=
  let t := tag ix
  match ix.field.reftype with
  | .Llist => s!"Cascdel.llistDef ctx_{t} {del.quote}"
  | .Ptrary => s!"Cascdel.ptraryDef ctx_{t} {del.quote}"
  | .Ptr => s!"Cascdel.ptrDef ctx_{t} {del.quote}"   -- card `tier3-small`
  | .Rbtree => s!"Cascdel.llistDef ctx_{t} {del.quote}"   -- card `tier4`
  | .Bheap => s!"Cascdel.bheapDef ctx_{t} {del.quote}"   -- card `tier3-last`
  | _ => s!"Cascdel.thashDef ctx_{t} {del.quote}"

/-- One `Cascdel`'s section: `Cascdel.llist_after`, `ptrary_after` or
`thash_after` for the field (the chained hash as a `ThashC.G`). -/
def cascdelSection (d : Dmmeta.Db) (ix : Indexed) (del : Ident) : String :=
  let t := tag ix
  let (thm, field, lks) := match ix.field.reftype with
    | .Llist => ("llist_after", s!"ctx_{t}", [s!"{t}_lk_First"])
    | .Ptrary => ("ptrary_after", s!"pa_{t}", [s!"{t}_lk_qLast"])
    | .Ptr => ("ptr_after", s!"ctx_{t}", [])   -- card `tier3-small`
    | .Rbtree => ("rbtree_after", s!"tr_{t}", [s!"{t}_lk_First"])   -- card `tier4`
    | .Bheap => ("bheap_after", s!"bh_{t}", [s!"{t}_lk_First"])   -- card `tier3-last`
    | _ => ("thash_after", if (strKeyOf d ix).isSome || isNuHash d ix then s!"th_{t}" else s!"th_{t}.toG", [])
  let fc := if ix.field.reftype == .Llist || ix.field.reftype == .Ptr then field else s!"{field}.c"
  let term := s!"@Cascdel.{thm} {field} {del.quote} program {" ".intercalate ([s!"{t}_lk_Cascdel"] ++ lks)}"
  s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`{ix.field.reftype.name}`): `Cascdel` (card `cascdel`) -/

theorem {t}_lk_Cascdel : lookupFun program ({fc}.fn \"Cascdel\") = .ok ({cascdelTerm ix del}) := by rfl

/-- `{ix.ctx.fn "Cascdel"}`: `Cascdel.{thm}` for this field, every row given to `{del}`. -/
theorem {t}_Cascdel : type_of% ({term}) :=
  {term}

"

/-- The `GetOrCreate`s, with `Schema.getOrCreateOf`'s arguments. -/
def getOrCreateIxs (d : Dmmeta.Db) (ixs : List Indexed) :
    List (Indexed × (Ident × Ident × Ident × Ident × ScalarTy)) :=
  ixs.filterMap fun ix => (getOrCreateOf d ixs ix).map (ix, ·)

/-- A `GetOrCreate`'s definition, as text. -/
def getOrCreateTerm (ix : Indexed) (a : Ident × Ident × Ident × Ident × ScalarTy) : String :=
  let (del, al, xm, k, kt) := a
  s!"Cascdel.getOrCreateDef ctx_{tag ix} {del.quote} {al.quote} {xm.quote} {k.quote} ({pr kt})"

/-- One `GetOrCreate`'s section: its four cases, each from its callees'
answers (`Find`'s, `Alloc`'s, `XrefMaybe`'s, `Delete`'s). -/
def getOrCreateSection (ix : Indexed) (a : Ident × Ident × Ident × Ident × ScalarTy) : String := Id.run do
  let t := tag ix
  let (del, al, xm, k, kt) := a
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Thash`): `GetOrCreate` (card `cascdel`) -/

theorem {t}_lk_GetOrCreate : lookupFun program (ctx_{t}.fn \"GetOrCreate\") = .ok ({getOrCreateTerm ix a}) := by rfl

"
  for (nm, thm) in [("GetOrCreateFound", "getOrCreate_found"), ("GetOrCreateCreated", "getOrCreate_created"),
      ("GetOrCreateRefused", "getOrCreate_refused"), ("GetOrCreateNoMem", "getOrCreate_noMem")] do
    let term := s!"@Cascdel.{thm} ctx_{t} {del.quote} {al.quote} {xm.quote} {k.quote} ({pr kt}) program {t}_lk_GetOrCreate"
    out := out ++ s!"/-- `{ix.ctx.fn "GetOrCreate"}`: `Cascdel.{thm}` for this field. -/
theorem {t}_{nm} : type_of% ({term}) :=
  {term}

"
  return out

/-! ### cards `lru`, `winmm`, `wheel` -/

/-- One `amcc.lru` record's generated spec section. -/
def lruSection (ix : Indexed) (cfg : Lru.Cfg) : String := Id.run do
  let t := tag ix
  let ageArg := match cfg.agefld with | some af => s!"(some {af.quote})" | none => "none"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Llist`): `amcc.lru` (card `lru`) -/

theorem {t}_lk_Touch : lookupFun program (ctx_{t}.fn \"Touch\") = .ok (Lru.touchDef ctx_{t} {ageArg}) := by rfl

"
  match cfg.agefld with
  | none =>
    let term := s!"@Lru.touch_spec ctx_{t} program (Llist.valid ctx_{t}) {t}_lk_Touch {t}_lk_Remove {t}_lk_Insert"
    out := out ++ s!"/-- `{ix.ctx.fn "Touch"}`: `Lru.touch_spec` for this list. -/
theorem {t}_Touch : type_of% ({term}) :=
  {term}

"
  | some af =>
    let term1 := s!"@Lru.touch_age_spec ctx_{t} program {af.quote} (Llist.valid ctx_{t}) (by decide) (by decide) {t}_lk_Touch {t}_lk_Remove {t}_lk_Insert"
    let term2 := s!"@Lru.touch_age_aged ctx_{t} program {af.quote} (Llist.valid ctx_{t}) (by decide) (by decide) {t}_lk_Touch {t}_lk_Remove {t}_lk_Insert"
    out := out ++ s!"/-- `{ix.ctx.fn "Touch"}`: `Lru.touch_age_spec` for this list. -/
theorem {t}_Touch : type_of% ({term1}) :=
  {term1}

/-- `{ix.ctx.fn "Touch"}`: `Lru.touch_age_aged` for this list. -/
theorem {t}_TouchAged : type_of% ({term2}) :=
  {term2}

"
  match cfg.maxfld, cfg.del with
  | some mf, some del =>
    let term := s!"@Lru.makeRoom_after ctx_{t} {mf.quote} {del.quote} program {t}_lk_MakeRoom {t}_lk_First"
    out := out ++ s!"theorem {t}_lk_MakeRoom : lookupFun program (ctx_{t}.fn \"MakeRoom\") = .ok (Lru.makeRoomDef ctx_{t} {mf.quote} {del.quote}) := by rfl

/-- `{ix.ctx.fn "MakeRoom"}`: `Lru.makeRoom_after` for this list. -/
theorem {t}_MakeRoom : type_of% ({term}) :=
  {term}

"
  | _, _ => pure ()
  match cfg.agefld, cfg.del with
  | some af, some del =>
    let term := s!"@Lru.expire_after ctx_{t} {af.quote} {del.quote} program {t}_lk_Expire {t}_lk_First"
    out := out ++ s!"theorem {t}_lk_Expire : lookupFun program (ctx_{t}.fn \"Expire\") = .ok (Lru.expireDef ctx_{t} {af.quote} {del.quote}) := by rfl

/-- `{ix.ctx.fn "Expire"}`: `Lru.expire_after` for this list. -/
theorem {t}_Expire : type_of% ({term}) :=
  {term}

"
  | _, _ => pure ()
  return out

/-- One `amcc.winmm` record's generated spec section. -/
def winmmSection (ix mix : Indexed) : String :=
  let t := tag ix
  let tm := tag mix
  let tBest := s!"@Winmm.best_spec wm_{t} program {t}_wmValid {t}_lk_Best {tm}_lk_First"
  let tPop := s!"@Winmm.pop_spec wm_{t} program {t}_wmValid {t}_lk_Pop {t}_lk_First {tm}_lk_First {t}_lk_Remove {t}_lk_RemoveFirst {tm}_lk_Remove {tm}_lk_RemoveFirst"
  let tPush := s!"@Winmm.push_spec wm_{t} program {t}_wmValid {t}_lk_Push {t}_lk_Insert {tm}_lk_Last {tm}_lk_Remove {tm}_lk_Insert"
  s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Llist`): `amcc.winmm` (card `winmm`) -/

theorem {t}_wmValid : wm_{t}.Valid := by decide

theorem {t}_lk_Best : lookupFun program (ctx_{t}.fn \"Best\") = .ok (Winmm.bestDef wm_{t}) := by rfl
theorem {t}_lk_Pop : lookupFun program (ctx_{t}.fn \"Pop\") = .ok (Winmm.popDef wm_{t}) := by rfl
theorem {t}_lk_Push : lookupFun program (ctx_{t}.fn \"Push\") = .ok (Winmm.pushDef wm_{t}) := by rfl

/-- `{ix.ctx.fn "Best"}`: `Winmm.best_spec` for this window. -/
theorem {t}_Best : type_of% ({tBest}) :=
  {tBest}

/-- `{ix.ctx.fn "Pop"}`: `Winmm.pop_spec` for this window. -/
theorem {t}_Pop : type_of% ({tPop}) :=
  {tPop}

/-- `{ix.ctx.fn "Push"}`: `Winmm.push_spec` for this window. -/
theorem {t}_Push : type_of% ({tPush}) :=
  {tPush}

/-- Frame law `Winmm.wrep_reads` for this window. -/
theorem {t}_WRepReads : type_of% (Winmm.wrep_reads wm_{t}) :=
  Winmm.wrep_reads wm_{t}

"

/-- One Stage-A `amcc.wheel` record's generated spec section. -/
def wheelSection (ix lix : Indexed) : String :=
  let t := tag ix
  let tl := tag lix
  let tAddOk := s!"@Wheel.add_ok wh_{t} program {t}_whValid {t}_lk_Add {t}_lk_qFind {tl}_lk_Insert"
  let tAddRef := s!"@Wheel.add_refused wh_{t} program {t}_whValid {t}_lk_Add"
  let tCancel := s!"@Wheel.cancel_spec wh_{t} program {t}_whValid {t}_lk_Cancel {t}_lk_qFind {tl}_lk_Remove"
  let tPopSome := s!"@Wheel.popDue_some wh_{t} program {t}_whValid {t}_lk_PopDue {t}_lk_qFind {tl}_lk_Remove {tl}_lk_RemoveFirst"
  let tPopNone := s!"@Wheel.popDue_none wh_{t} program {t}_whValid {t}_lk_PopDue {t}_lk_qFind {tl}_lk_RemoveFirst"
  let tTickOk := s!"@Wheel.tick_ok wh_{t} program {t}_whValid {t}_lk_Tick {t}_lk_qFind {tl}_lk_EmptyQ"
  let tTickRef := s!"@Wheel.tick_refused wh_{t} program {t}_whValid {t}_lk_Tick {t}_lk_qFind {tl}_lk_EmptyQ"
  let tNextDue := s!"@Wheel.nextDue_spec wh_{t} program {t}_whValid {t}_lk_NextDue {t}_lk_qFind {tl}_lk_First"
  let tPendN := s!"@Wheel.n_spec wh_{t} program {t}_lk_PendingN"
  s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Inlary`): `amcc.wheel` (card `wheel`) -/

theorem {t}_whValid : wh_{t}.Valid := by decide

theorem {t}_lk_Add : lookupFun program (ctx_{t}.fn \"Add\") = .ok (Wheel.addDef wh_{t}) := by rfl
theorem {t}_lk_Cancel : lookupFun program (ctx_{t}.fn \"Cancel\") = .ok (Wheel.cancelDef wh_{t}) := by rfl
theorem {t}_lk_PopDue : lookupFun program (ctx_{t}.fn \"PopDue\") = .ok (Wheel.popDueDef wh_{t}) := by rfl
theorem {t}_lk_Tick : lookupFun program (ctx_{t}.fn \"Tick\") = .ok (Wheel.tickDef wh_{t}) := by rfl
theorem {t}_lk_NextDue : lookupFun program (ctx_{t}.fn \"NextDue\") = .ok (Wheel.nextDueDef wh_{t}) := by rfl
theorem {t}_lk_PendingN : lookupFun program (ctx_{t}.fn \"PendingN\") = .ok (Wheel.nDef wh_{t}) := by rfl

/-- `{ix.ctx.fn "Add"}`: `Wheel.add_ok` for this wheel. -/
theorem {t}_AddOk : type_of% ({tAddOk}) :=
  {tAddOk}

/-- `{ix.ctx.fn "Add"}`: `Wheel.add_refused` for this wheel. -/
theorem {t}_AddRefused : type_of% ({tAddRef}) :=
  {tAddRef}

/-- `{ix.ctx.fn "Cancel"}`: `Wheel.cancel_spec` for this wheel. -/
theorem {t}_Cancel : type_of% ({tCancel}) :=
  {tCancel}

/-- `{ix.ctx.fn "PopDue"}`: `Wheel.popDue_some` for this wheel. -/
theorem {t}_PopDueSome : type_of% ({tPopSome}) :=
  {tPopSome}

/-- `{ix.ctx.fn "PopDue"}`: `Wheel.popDue_none` for this wheel. -/
theorem {t}_PopDueNone : type_of% ({tPopNone}) :=
  {tPopNone}

/-- `{ix.ctx.fn "Tick"}`: `Wheel.tick_ok` for this wheel. -/
theorem {t}_TickOk : type_of% ({tTickOk}) :=
  {tTickOk}

/-- `{ix.ctx.fn "Tick"}`: `Wheel.tick_refused` for this wheel. -/
theorem {t}_TickRefused : type_of% ({tTickRef}) :=
  {tTickRef}

/-- `{ix.ctx.fn "NextDue"}`: `Wheel.nextDue_spec` for this wheel. -/
theorem {t}_NextDue : type_of% ({tNextDue}) :=
  {tNextDue}

/-- `{ix.ctx.fn "PendingN"}`: `Wheel.n_spec` for this wheel. -/
theorem {t}_PendingN : type_of% ({tPendN}) :=
  {tPendN}

/-- Frame law `Wheel.wrep_reads` for this wheel. -/
theorem {t}_WRepReads : type_of% (Wheel.wrep_reads wh_{t}) :=
  Wheel.wrep_reads wh_{t}

"

/-- One `amcc.rangemap` record's generated spec section. -/
def rangemapSection (ix : Indexed) (cfg : Rangemap.Cfg) : String := Id.run do
  let t := tag ix
  let tFC := s!"@Rangemap.findCover_spec rm_{t} program {t}_rmValid {t}_names {t}_lk_FindCover {t}_lk_FirstGe {t}_lk_Prev {t}_lk_Last"
  let tFO := s!"@Rangemap.firstOverlap_spec rm_{t} program {t}_rmValid {t}_names {t}_lk_FirstOverlap {t}_lk_FirstGe {t}_lk_Prev {t}_lk_Last"
  let tIOk := s!"@Rangemap.insertMaybe_ok rm_{t} program {t}_rmValid {t}_names {t}_lk_InsertMaybe {t}_lk_FirstOverlap {t}_lk_FirstGe {t}_lk_Prev {t}_lk_Last {t}_lk_InsertImpl {t}_lk_Insert"
  let tIRef := s!"@Rangemap.insertMaybe_refused rm_{t} program {t}_rmValid {t}_names {t}_lk_InsertMaybe {t}_lk_FirstOverlap {t}_lk_FirstGe {t}_lk_Prev {t}_lk_Last"
  let mut out := s!"/-! ## `{ix.ownerName}.{ix.field.name}` (`Rbtree`): `amcc.rangemap` (card `rangemap`) -/

theorem {t}_rmValid : rm_{t}.Valid := by decide

theorem {t}_lk_FindCover : lookupFun program (ctx_{t}.fn \"FindCover\") = .ok (Rangemap.findCoverDef rm_{t}) := by rfl
theorem {t}_lk_FirstOverlap : lookupFun program (ctx_{t}.fn \"FirstOverlap\") = .ok (Rangemap.firstOverlapDef rm_{t}) := by rfl
theorem {t}_lk_InsertMaybe : lookupFun program (ctx_{t}.fn \"InsertMaybe\") = .ok (Rangemap.insertMaybeDef rm_{t}) := by rfl

/-- `{ix.ctx.fn "FindCover"}`: `Rangemap.findCover_spec` for this range map. -/
theorem {t}_FindCover : type_of% ({tFC}) :=
  {tFC}

/-- `{ix.ctx.fn "FirstOverlap"}`: `Rangemap.firstOverlap_spec` for this range map. -/
theorem {t}_FirstOverlap : type_of% ({tFO}) :=
  {tFO}

/-- `{ix.ctx.fn "InsertMaybe"}`: `Rangemap.insertMaybe_ok` for this range map. -/
theorem {t}_InsertMaybeOk : type_of% ({tIOk}) :=
  {tIOk}

/-- `{ix.ctx.fn "InsertMaybe"}`: `Rangemap.insertMaybe_refused` for this range map. -/
theorem {t}_InsertMaybeRefused : type_of% ({tIRef}) :=
  {tIRef}

"
  match cfg.del with
  | some del =>
    let tIM := s!"@Rangemap.insertMerge_after rm_{t} {del.quote} program {t}_rmValid {t}_names {t}_lk_InsertMerge {t}_lk_FirstGe {t}_lk_Prev {t}_lk_Last {t}_lk_Next {t}_lk_InsertImpl {t}_lk_Insert"
    out := out ++ s!"theorem {t}_lk_InsertMerge : lookupFun program (ctx_{t}.fn \"InsertMerge\") = .ok (Rangemap.insertMergeDef rm_{t} {del.quote}) := by rfl

/-- `{ix.ctx.fn "InsertMerge"}`: `Rangemap.insertMerge_after` for this range map. -/
theorem {t}_InsertMerge : type_of% ({tIM}) :=
  {tIM}

"
  | none => pure ()
  return out

/-! ### card `t5a`: `Fconst` -/

/-- A field with constants: its prefix in the file. -/
def fcTag (f : Fconst.Fc) : String := s!"{f.owner}_{f.fld}"

/-- The C names of a field's constant functions. -/
def fconstFns (f : Fconst.Fc) : List Ident := (Fconst.defs f).map (·.name)

/-- One field's `Fconst` section: `Valid` by `decide`, the lookups, and the
seven call specifications for this field. -/
def fconstSection (f : Fconst.Fc) : String := Id.run do
  let t := fcTag f
  let mut out := s!"/-! ## `{f.owner}.{f.fld}` (`Fconst`) -/\n\ntheorem fc_{t}_valid : Fconst.Fc.Valid fc_{t} := by decide\n\n"
  for (op, df) in [("GetEnum", "getEnumDef"), ("SetEnum", "setEnumDef"), ("ToCstr", "toCstrDef"), ("Print", "printDef"),
      ("SetStrptrMaybe", "setStrptrMaybeDef"), ("SetStrptr", "setStrptrDef")] do
    out := out ++ s!"theorem fc_{t}_lk_{op} : lookupFun program (fc_{t}.fn {op.quote}) = .ok (Fconst.{df} fc_{t}) := by rfl\n"
  out := out ++ s!"theorem fc_{t}_lk_ReadStrptrMaybe : lookupFun program (Templates.Ssim.fieldReadName fc_{t}.owner fc_{t}.asFld) =
    .ok (Fconst.readStrptrMaybeDef fc_{t}) := by rfl
theorem fc_{t}_lk_u64ok : lookupFun program \"span_parse_u64_ok\" = .ok Amcc.Gen.SpanLib.parseU64OkDef := by rfl
theorem fc_{t}_lk_u64 : lookupFun program \"span_parse_u64\" = .ok Amcc.Gen.SpanLib.parseU64Def := by rfl
theorem fc_{t}_lk_put : lookupFun program \"ssim_put_u64\" = .ok Amcc.Gen.SsimLib.putU64Def := by rfl

"
  let thms : List (String × String) :=
    [ ("GetEnum", s!"@Fconst.getEnum_spec program fc_{t} fc_{t}_lk_GetEnum"),
      ("SetEnum", s!"@Fconst.setEnum_spec program fc_{t} fc_{t}_lk_SetEnum"),
      ("SetStrptrMaybe", s!"@Fconst.setStrptrMaybe_spec program fc_{t} fc_{t}_valid fc_{t}_lk_SetStrptrMaybe"),
      ("SetStrptr", s!"@Fconst.setStrptr_spec program fc_{t} fc_{t}_valid fc_{t}_lk_SetStrptr fc_{t}_lk_SetStrptrMaybe fc_{t}_lk_SetEnum"),
      ("ReadStrptrMaybe", s!"@Fconst.readStrptrMaybe_spec program fc_{t} fc_{t}_valid fc_{t}_lk_u64ok fc_{t}_lk_u64 fc_{t}_lk_ReadStrptrMaybe fc_{t}_lk_SetStrptrMaybe"),
      ("ToCstr", s!"@Fconst.toCstr_spec program fc_{t} fc_{t}_valid fc_{t}_lk_ToCstr"),
      ("Print", s!"@Fconst.print_spec program fc_{t} fc_{t}_valid fc_{t}_lk_Print fc_{t}_lk_ToCstr fc_{t}_lk_put") ]
  for (op, term) in thms do
    out := out ++ s!"/-- `{f.fn op}`: `Fconst` for this field. -/
theorem {t}_{op} : type_of% ({term}) :=
  {term}

"
  return out
/-! ### card `t5b`: `fdec`, `numstr`, `substr` -/

/-- One `t5b` field's module: its title, the functions it covers, its
declaration, its emitter term and its section. -/
structure T5bItem where
  title : String
  fns : List Ident
  decl : String
  funs : String
  body : String

/-- The lookups of a `t5b` field: `(op, name term, definition term)`. -/
def t5bLookups (x : String) (ls : List (String × String × String)) : String :=
  String.join (ls.map (fun (op, nm, df) =>
    s!"theorem {x}_lk_{op} : lookupFun program ({nm}) = .ok ({df}) := by rfl\n")) ++ "\n"

/-- The call specifications of a `t5b` field: `(name, theorem, arguments)`. -/
def t5bSpecs (x : String) (ls : List (String × String × String)) : String :=
  String.join (ls.map (fun (op, thm, args) =>
    let term := s!"@T5b.{thm} {args}"
    s!"/-- `{op}`: `T5b.{thm}` for this field. -/\ntheorem {x}_{op} : type_of% ({term}) :=\n  {term}\n\n"))

/-- Every `fdec`, `numstr` and `substr` field (`T5b.fdecs`, …), in the order
`genSchema` emits their functions. -/
def t5bItems (d : Dmmeta.Db) : List T5bItem :=
  (T5b.fdecs d).zipIdx.map (fun (q, k) =>
    let x := s!"t5fd_{k}"
    { title := s!"`{q.owner}.{q.fld}` (`fdec`, {q.np} places)"
      fns := ["GetScale", "GetInt", "Print", "ReadOk", "ReadVal", "ReadStrptrMaybe"].map q.fn
      decl := s!"def {x} : T5b.Fd := {pr q}\n\n"
      funs := s!"T5b.Fd.funs {x}"
      body := s!"theorem {x}_valid : T5b.Fd.Valid {x} := by decide\n\n" ++
        t5bLookups x [("GetScale", s!"{x}.fn \"GetScale\"", s!"T5b.getScaleDef {x}"),
          ("GetInt", s!"{x}.fn \"GetInt\"", s!"T5b.getIntDef {x}"), ("Print", s!"{x}.fn \"Print\"", s!"T5b.printDef {x}"),
          ("put", "\"ssim_put_u64\"", "SsimLib.putU64Def"), ("ReadOk", s!"{x}.fn \"ReadOk\"", s!"T5b.readOkDef {x}"),
          ("ReadVal", s!"{x}.fn \"ReadVal\"", s!"T5b.readValDef {x}"),
          ("ReadStrptrMaybe", s!"{x}.fn \"ReadStrptrMaybe\"", s!"T5b.readDef {x}")] ++
        t5bSpecs x [("GetScale", "getScale_spec", s!"{x} program {x}_valid {x}_lk_GetScale"),
          ("GetInt", "getInt_spec", s!"{x} program {x}_valid {x}_lk_GetInt"),
          ("Print", "print_spec", s!"{x} program {x}_valid {x}_lk_Print {x}_lk_put"),
          ("ReadOk", "readOk_spec", s!"{x} program {x}_valid {x}_lk_ReadOk"),
          ("ReadVal", "readVal_spec", s!"{x} program {x}_valid {x}_lk_ReadVal"),
          ("ReadStrptrMaybe", "readStrptr_spec",
            s!"{x} program {x}_valid {x}_lk_ReadStrptrMaybe {x}_lk_ReadOk {x}_lk_ReadVal")] }) ++
  (T5b.numstrs d).zipIdx.map (fun (z, k) =>
    let x := s!"t5ns_{k}"
    { title := s!"`{z.owner}.{z.fld}` (`numstr`)"
      fns := ["Getnum", "GetnumOk", "Geti64", "GetnumDflt"].map z.fn
      decl := s!"def {x} : T5b.Ns := {pr z}\n\n"
      funs := s!"T5b.Ns.funs {x}"
      body := s!"theorem {x}_valid : T5b.Ns.Valid {x} := by decide\n\n" ++
        t5bLookups x [("Getnum", s!"{x}.fn \"Getnum\"", s!"T5b.getnumDef {x}"),
          ("GetnumOk", s!"{x}.fn \"GetnumOk\"", s!"T5b.getnumOkDef {x}"),
          ("Geti64", s!"{x}.fn \"Geti64\"", s!"T5b.geti64Def {x}"),
          ("GetnumDflt", s!"{x}.fn \"GetnumDflt\"", s!"T5b.getnumDfltDef {x}"),
          ("parse", s!"{x}.parseFn", s!"{x}.parseDef"), ("ok", s!"{x}.okFn", s!"{x}.okDef")] ++
        t5bSpecs x [("Getnum", "getnum_spec", s!"{x} program {x}_valid {x}_lk_Getnum {x}_lk_parse"),
          ("GetnumOk", "getnumOk_spec", s!"{x} program {x}_valid {x}_lk_GetnumOk {x}_lk_ok {x}_lk_parse"),
          ("Geti64", "geti64_spec", s!"{x} program {x}_valid {x}_lk_Geti64 {x}_lk_Getnum {x}_lk_parse"),
          ("GetnumDflt", "getnumDflt_spec",
            s!"{x} program {x}_valid {x}_lk_GetnumDflt {x}_lk_Getnum {x}_lk_GetnumOk {x}_lk_ok {x}_lk_parse")] }) ++
  (T5b.substrs d).zipIdx.map (fun (b, k) =>
    let x := s!"t5sb_{k}"
    { title := s!"`{b.owner}.{b.fld}` (`substr` of `{b.src}`)"
      fns := (T5b.Sb.funs b).map (·.name)
      decl := s!"def {x} : T5b.Sb := {pr b}\n\n"
      funs := s!"T5b.Sb.funs {x}"
      body := t5bLookups x [("Get2", s!"{x}.fn \"Get2\"", s!"T5b.get2Def {x}"), ("Get", s!"{x}.fn \"Get\"", s!"T5b.getDef {x}")] ++
        t5bSpecs x [("Get2", "get2_spec", s!"program {x} {x}_lk_Get2"),
          ("Get", "get_spec", s!"program {x} {x}_lk_Get {x}_lk_Get2")] })

/-! ### card `t6c`: length-framed messages (`Msgs`) and the Kafka codec (`Kafka`) -/

/-- The schema's messages, as the generator resolves them. -/
def msgsOf (d : Dmmeta.Db) : List Msgs.Mg := (Msgs.resolve d).toOption.getD []

/-- The schema's Kafka ctypes, as the generator resolves them. -/
def kafkasOf (d : Dmmeta.Db) : List Kafka.Kc := (Kafka.resolve d).toOption.getD []

/-- A message's functions. -/
def msgsFns (g : Msgs.Mg) : List Ident := (Msgs.defs g).map (·.name)

/-- A message's section: `Valid` by `decide`, the lookups, the call
specifications; for `Print` and `ReadStrptrMaybe` the record's `cfmt`
facts, from the record's module. -/
def msgsSection (g : Msgs.Mg) : String := Id.run do
  let t := g.owner
  let mut out := s!"/-! ## `{t}` (`dmmeta.lenfld`): a length-framed message (card `t6c`) -/\n\n" ++
    s!"theorem mg_{t}_valid : Msgs.Mg.Valid mg_{t} := by decide\n\n" ++
    s!"theorem mg_{t}_lk_GetMsgLength : lookupFun program mg_{t}.lenFn = .ok (Msgs.lenDef mg_{t}) := by rfl\n\n"
  let lenTerm := s!"@Msgs.len_spec program mg_{t} mg_{t}_valid mg_{t}_lk_GetMsgLength"
  out := out ++ s!"/-- `{g.lenFn}`: `Msgs.len_spec`. -/\ntheorem {g.lenFn} : type_of% ({lenTerm}) :=\n  {lenTerm}\n\n"
  match g.opt with
  | none => pure ()
  | some op =>
    let c := op.arg
    let opT := s!"(mg_{t}.opt.getD default)"
    out := out ++ s!"theorem mg_{t}_lk_Get : lookupFun program (mg_{t}.fn {opT} \"Get\") = .ok (Msgs.getDef mg_{t} {opT}) := by rfl\n\n"
    let mut thms : List (String × String) :=
      [ ("Get", s!"@Msgs.get_spec program mg_{t} mg_{t}_valid {opT} rfl mg_{t}_lk_Get") ]
    if op.cfmt then
      out := out ++ s!"theorem mg_{t}_lk_Print : lookupFun program (mg_{t}.fn {opT} \"Print\") = .ok (Msgs.printDef mg_{t} {opT}) := by rfl\n\n"
      thms := thms ++ [("Print", s!"@Msgs.print_spec program mg_{t} mg_{t}_valid {opT} rfl mg_{t}_lk_Print {c}_printers tag_{c} fmt_{c} {c}_lk_Print")]
    if op.readQ then
      out := out ++ s!"theorem mg_{t}_lk_ReadStrptrMaybe : lookupFun program (mg_{t}.fn {opT} \"ReadStrptrMaybe\") = .ok (Msgs.readDef mg_{t} {opT}) := by rfl\n\n"
      thms := thms ++ [("ReadStrptrMaybe", s!"@Msgs.read_spec program mg_{t} mg_{t}_valid {opT} rfl mg_{t}_lk_ReadStrptrMaybe tag_{c} fmt_{c} {c}_readers {c}_lk_ReadFieldMaybe {c}_lk_ReadStrptrMaybe {c}_init {c}_distinct (by decide)"),
        ("ReadPresent", s!"@Msgs.read_present mg_{t} mg_{t}_valid {opT} rfl rfl")]
    for (nm, term) in thms do
      out := out ++ s!"/-- `{t}.{op.fld}`: `Msgs` for this `Opt`. -/\ntheorem {t}_{op.fld}_{nm} : type_of% ({term}) :=\n  {term}\n\n"
  return out

/-- A Kafka ctype's functions. -/
def kafkaFns (k : Kafka.Kc) : List Ident := (Kafka.defs k).map (·.name)

/-- A Kafka ctype's section: `Valid` by `decide`, the lookups, the two call
specifications and the round trip. -/
def kafkaSection (k : Kafka.Kc) : String := Id.run do
  let t := k.name
  let mut out := s!"/-! ## `{t}` (`dmmeta.ckafka`): the Kafka codec (card `t6c`) -/\n\n" ++
    s!"theorem kc_{t}_valid : Kafka.Kc.Valid kc_{t} := by decide\n\n" ++
    s!"theorem kc_{t}_lk_KafkaEncode : lookupFun program (kc_{t}.fn \"KafkaEncode\") = .ok (Kafka.encodeDef kc_{t}) := by rfl\n" ++
    s!"theorem kc_{t}_lk_KafkaDecode : lookupFun program (kc_{t}.fn \"KafkaDecode\") = .ok (Kafka.decodeDef kc_{t}) := by rfl\n\n"
  let thms : List (String × String) :=
    [ ("KafkaEncode", s!"@Kafka.encode_spec program kc_{t} kc_{t}_valid kc_{t}_lk_KafkaEncode"),
      ("KafkaDecode", s!"@Kafka.decode_spec program kc_{t} kc_{t}_valid kc_{t}_lk_KafkaDecode"),
      ("KafkaRoundTrip", s!"@Kafka.roundtrip program kc_{t} kc_{t}_valid kc_{t}_lk_KafkaEncode kc_{t}_lk_KafkaDecode") ]
  for (nm, term) in thms do
    out := out ++ s!"/-- `{t}`: `Kafka` for this ctype. -/\ntheorem {t}_{nm} : type_of% ({term}) :=\n  {term}\n\n"
  return out

/-! ### card `t6b`: a ssim line into a new row (`ssim-load`) -/

/-- The load tables (`Schema.loadsOf`), and the root's C name. -/
def loadLds (d : Dmmeta.Db) (ixs : List Indexed) : List SsimLoad.Ld :=
  loadsOf d ixs (((xrefsByElem d ixs).toOption.getD []).map (·.1))

/-- The C names of the load functions. -/
def loadFns (root : Ident) (ls : List SsimLoad.Ld) : List Ident := (SsimLoad.funs root ls).map (·.name)

/-- The load functions' section: the lookups, and each composite's cases
instantiated (`Gen/SsimLoadProof.lean`). -/
def loadSection (root : Ident) (ls : List SsimLoad.Ld) : String := Id.run do
  let mut out := "/-! ## Lines into new rows (`ssim-load`) -/\n\n"
  let thm (nm term : String) (doc : String) : String :=
    s!"/-- `{nm}`: `{doc}`. -/\ntheorem {nm} : type_of% ({term}) :=\n  {term}\n\n"
  for l in ls do
    let e := l.elem
    if l.ssim then
      out := out ++ s!"theorem ld_{e}_lk_Ins : lookupFun program (ld_{e}.fn \"InsertStrptrMaybe\") = .ok (SsimLoad.insDef ld_{e}) := by rfl\n\n"
      for (c, t) in [("Kept", "insertStrptr_kept"), ("Unread", "insertStrptr_unread"),
          ("Refused", "insertStrptr_refused"), ("NoMem", "insertStrptr_noMem")] do
        out := out ++ thm s!"{e}_InsertStrptrMaybe{c}" s!"@SsimLoad.{t} program ld_{e} ld_{e}_lk_Ins" s!"SsimLoad.{t}"
    if l.cp.isSome then
      out := out ++ s!"theorem ld_{e}_lk_InsM : lookupFun program (ld_{e}.fn \"InsertMaybe\") = .ok (SsimLoad.insMDef ld_{e} (ld_{e}.cp.getD [])) := by rfl\n"
      out := out ++ s!"theorem ld_{e}_nodup : ((ld_{e}.cp.getD []).map Prod.fst).Nodup := by decide\n\n"
      for (c, t, h) in [("Kept", "insertMaybe_kept", s!" ld_{e}_nodup"), ("Refused", "insertMaybe_refused", s!" ld_{e}_nodup"),
          ("NoMem", "insertMaybe_noMem", "")] do
        out := out ++ thm s!"{e}_InsertMaybe{c}" s!"@SsimLoad.{t} program ld_{e} (ld_{e}.cp.getD []){h} ld_{e}_lk_InsM" s!"SsimLoad.{t}"
  let ss := ls.filter (·.ssim)
  if !ss.isEmpty then
    let all := s!"[{", ".intercalate (ss.map (fun l => s!"ld_{l.elem}"))}]"
    out := out ++ s!"theorem ld_lk_skip : lookupFun program \"ssim_skip_ws\" = .ok Amcc.Gen.SsimLib.skipWsDef := by rfl
theorem ld_lk_fws : lookupFun program \"ssim_find_ws\" = .ok Amcc.Gen.SsimLib.findWsDef := by rfl
theorem ld_lk_disp : lookupFun program \"{root}_InsertStrptrMaybe\" = .ok (SsimLoad.dispDef \"{root}\" {all}) := by rfl
theorem ld_tags : ∀ l' ∈ {all}, l'.tag.length < 4294967296 := by decide

"
    for (l, i) in ss.zipIdx do
      let pre := s!"[{", ".intercalate ((ss.take i).map (fun l => s!"ld_{l.elem}"))}]"
      let post := s!"[{", ".intercalate ((ss.drop (i + 1)).map (fun l => s!"ld_{l.elem}"))}]"
      let term := s!"@SsimLoad.dispatch_hit program \"{root}\" {pre} {post} ld_{l.elem} ld_lk_disp ld_lk_skip ld_lk_fws ld_tags"
      out := out ++ thm s!"{root}_InsertStrptrMaybe_{l.elem}" term "SsimLoad.dispatch_hit"
    out := out ++ thm s!"{root}_InsertStrptrMaybeMiss"
      s!"@SsimLoad.dispatch_miss program \"{root}\" {all} ld_lk_disp ld_lk_skip ld_lk_fws ld_tags" "SsimLoad.dispatch_miss"
  return out

/-- card `t6b`: the `fcmp` section: `span_cmp`'s lookup, and each field's
`Cmp` and `Lt` instantiated (`Gen/FcmpProof.lean`). -/
def fcmpSection (fs : List Fcmp.Fc) (kss : List CcmpS.Cs) : String := Id.run do
  let mut out := "/-! ## String fields compared (`fcmp`) -/\n\ntheorem fcmp_lk_span_cmp : lookupFun program \"span_cmp\" = .ok Fcmp.cmpDef := by rfl\n\n"
  out := out ++ "/-- `span_cmp`: `Fcmp.cmp_mspec`. -/\ntheorem span_cmp_spec : type_of% (@Fcmp.cmp_mspec program) :=\n  @Fcmp.cmp_mspec program\n\n"
  for f in fs do
    let t := s!"{f.owner}_{f.fld}"
    out := out ++ s!"theorem fk_{t}_lk_Cmp : lookupFun program (fk_{t}.fn \"Cmp\") = .ok (Fcmp.fcmpDef fk_{t}) := by rfl
theorem fk_{t}_lk_Lt : lookupFun program (fk_{t}.fn \"Lt\") = .ok (Fcmp.fltDef fk_{t}) := by rfl

/-- `{f.fn "Cmp"}`: `Fcmp.fcmp_spec` for this field. -/
theorem {t}_Cmp : type_of% (@Fcmp.fcmp_spec program fk_{t} fk_{t}_lk_Cmp fcmp_lk_span_cmp) :=
  @Fcmp.fcmp_spec program fk_{t} fk_{t}_lk_Cmp fcmp_lk_span_cmp

/-- `{f.fn "Lt"}`: `Fcmp.flt_spec` for this field. -/
theorem {t}_Lt : type_of% (@Fcmp.flt_spec program fk_{t} fk_{t}_lk_Lt fcmp_lk_span_cmp) :=
  @Fcmp.flt_spec program fk_{t} fk_{t}_lk_Lt fcmp_lk_span_cmp

"
  -- a `ccmp` ctype with string fields (`Gen/CcmpSProof.lean`)
  for cs in kss do
    let c := cs.name
    out := out ++ s!"theorem cs_{c}_valid : CcmpS.Cs.Valid cs_{c} := by decide\n\n"
    let ops : List (String × String × String) := [("Cmp", "cmpDef", "cmp_spec"), ("Eq", "eqDef", "eq_spec")]
      ++ (if cs.order then [("Lt", "ltDef", "lt_spec")] else [])
      ++ (if cs.minmax then [("Min", "minDef", "min_spec"), ("Max", "maxDef", "max_spec")] else [])
    for (op, df, thm) in ops do
      let term := s!"@CcmpS.{thm} cs_{c} program cs_{c}_valid cs_{c}_lk_{op} fcmp_lk_span_cmp"
      out := out ++ s!"theorem cs_{c}_lk_{op} : lookupFun program (cs_{c}.fn \"{op}\") = .ok (CcmpS.{df} cs_{c}) := by rfl

/-- `{cs.fn op}`: `CcmpS.{thm}` for this ctype. -/
theorem {c}_{op} : type_of% ({term}) :=
  {term}

"
  return out

/-- **The schema's Lean files**, as (file name, text), named as the modules
`Amcc.Generated.<Stem>…` this repository builds them as:
* `<Stem>.lean`: the spec, the schema, the fields, the program, and which
  module covers each function;
* `<Stem>Spec<k>.lean`: the call specifications of the `k`-th proved field,
  one module per field so that `lake` checks them in parallel (the lookups
  are the cost, and grow with the program);
* `<Stem>Specs.lean`: imports every `Spec` module — what a client imports;
* `<Stem>Check.lean`: the generator re-run (`emitCheck`), for the smoke test.

`pre` is the module prefix the files import each other under
(`--module-prefix`): a client that checks them into its own tree passes its
own, and the files need no edit. -/
def emit (stem specText : String) (d0 : Dmmeta.Db) (p : Program) (pre : String := "Amcc.Generated") :
    List (String × String) :=
  let M := modName stem
  let d := d0.layoutSorted.withBuiltins
  let ixs := indexedFields d
  let ps := (proved d ixs).map (withCurs d)   -- card `cursors`
  let names := p.funs.map (·.name)
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let unxrefOf : CSubset.Ident → Option CSubset.Ident := fun e =>
    if xrefs.any (fun q => q.1 == e) then some s!"{e}_Unxref" else none
  let withFuns := ixs.filter (fun ix => (emitTerm d unxrefOf ix).isSome)
  -- card `lary`: a `Lary` is emitted with the pools, after the xrefs
  -- (card `inlary-rest`: and a counted `Inlary`)
  let rest := withFuns.filter (fun ix => ix.field.reftype != .Tpool && ix.field.reftype != .Lary && !inlaryCounted d ix)
  let pools := withFuns.filter (fun ix => ix.field.reftype == .Tpool || ix.field.reftype == .Lary || inlaryCounted d ix)
  let xfuns := p.funs.filter (fun fd => fd.name.endsWith "_XrefMaybe" || fd.name.endsWith "_Unxref")
  let ssimCs := cfmtCtypes d
  let kcs := ccmpCs d   -- card `t5c`
  let ins := inits d   -- card `t6a`
  let fcs := fconstFields d   -- card `t5a`
  let mgs := msgsOf d   -- card `t6c`
  let kfs := kafkasOf d   -- card `t6c`
  let lroot := (d.root.map Dmmeta.mangle).getD ""   -- card `t6b`
  let lds := loadLds d ixs   -- card `t6b`
  let fks := fcmpFields d   -- card `t6b`
  let kss := (ccmpSs d).toOption.getD []   -- card `t6b`
  let lrus := lrusOf d ixs   -- card `lru`
  let winmms := winmmsOf d ixs   -- card `winmm`
  let wheels := wheelsOf d ixs   -- card `wheel`
  let rangemaps := rangemapsOf d ixs   -- card `rangemap`
  let libNames := (p.funs.map (·.name)).filter isLibFun
  let xfunDecls := String.join (xfuns.zipIdx.map (fun (fd, i) =>
    s!"def xfun_{i} : FunDef := {pr fd}\n\n"))
  let xfunTerms := (chunkList 8 (xfuns.zipIdx.map (fun (_, i) => s!"xfun_{i}"))).map (fun grp =>
    s!"[{", ".intercalate grp}]")
  let funText := (if libNames.isEmpty then [] else [s!"[{", ".intercalate (libNames.map libConst)}]"])
    ++ rest.filterMap (emitTerm d unxrefOf) ++ xfunTerms
    ++ pools.filterMap (emitTerm d unxrefOf)
    ++ (let cs := cascdelIxs d ixs   -- card `cascdel`
        if cs.isEmpty then [] else [s!"[{", ".intercalate (cs.map (fun (ix, del) => cascdelTerm ix del))}]"])
    ++ (let gs := getOrCreateIxs d ixs
        if gs.isEmpty then [] else [s!"[{", ".intercalate (gs.map (fun (ix, a) => getOrCreateTerm ix a))}]"])
    ++ lrus.map (fun (ix, _) => s!"Lru.funs lru_{tag ix}")   -- card `lru`
    ++ winmms.map (fun (ix, _, _) => s!"Winmm.funs wm_{tag ix}")   -- card `winmm`
    ++ wheels.map (fun (ix, _, _) => s!"Wheel.funs wh_{tag ix}")   -- card `wheel`
    ++ rangemaps.map (fun (ix, _) => s!"Rangemap.funs rm_{tag ix}")   -- card `rangemap`
    ++ ixs.filterMap (cursTerm d)   -- card `cursors`
    ++ kcs.map (fun cc => s!"Ccmp.funs cc_{cc.name}")   -- card `t5c`
    ++ ssimCs.map (fun (c, _, _) => s!"Templates.Ssim.defsFor \"{c}\" tag_{c} fmt_{c}")
    ++ fcs.map (fun f => s!"Fconst.defs fc_{fcTag f}")   -- card `t5a`
    ++ (t5bItems d).map (·.funs)   -- card `t5b`
    ++ (let rs := ixs.filter (fun ix => ix.field.reftype == .Alias && aliasReads d ix)   -- card `t6a`
        if rs.isEmpty then [] else [s!"[{", ".intercalate (rs.map (fun ix => s!"Alias.readDef al_{tag ix}"))}]"])
    ++ (if ins.isEmpty then [] else [s!"[{", ".intercalate (ins.map (fun q => s!"Init.initDef ini_{q.c.owner}"))}]"])   -- card `t6a`
    ++ mgs.map (fun g => s!"Msgs.defs mg_{g.owner}") ++ kfs.map (fun k => s!"Kafka.defs kc_{k.name}")   -- card `t6c`
    ++ (if lds.isEmpty then [] else [s!"SsimLoad.funs \"{lroot}\" [{", ".intercalate (lds.map (fun l => s!"ld_{l.elem}"))}]"])   -- card `t6b`
    ++ (if fks.isEmpty && kss.isEmpty then [] else [s!"fcmpFuns [{", ".intercalate (fks.map (fun f => s!"fk_{f.owner}_{f.fld}"))}] {!kss.isEmpty}"])   -- card `t6b`
    ++ kss.map (fun cs => s!"CcmpS.funs cs_{cs.name}")
  let decls := String.join (withFuns.map (fun ix =>
    s!"/-- `{ix.ownerName}.{ix.field.name}`, a `{ix.field.reftype.name}`. -/\ndef ctx_{tag ix} : FieldCtx := {pr ix.ctx}\n\n" ++
    (if ix.field.reftype == .Rbtree then
      let (k, kt) := sortKey d ix
      s!"def tr_{tag ix} : RbtreeC.Tr := \{ c := ctx_{tag ix}, key := {k.quote}, kt := {pr kt} }\n\n"
    else if ix.field.reftype == .Thash then
      let (k, kt) := hashKey d ix
      if ix.openHash then s!"def oh_{tag ix} : OhashC.Oh := \{ c := ctx_{tag ix}, key := {k.quote}, kt := {pr kt} }\n\n"
      else match strKeyOf d ix, isNuHash d ix with
        | some sk, nu => s!"def th_{tag ix} : ThashC.G := ThashStr.strG ctx_{tag ix} {sk.quote}{if nu then " false" else ""}\n\n"
        | none, false => s!"def th_{tag ix} : ThashC.Th := \{ c := ctx_{tag ix}, key := {k.quote}, kt := {pr kt} }\n\n"
        | none, true =>
          s!"def thg_{tag ix} : ThashC.Th := \{ c := ctx_{tag ix}, key := {k.quote}, kt := {pr kt} }\n\n" ++
          s!"/-- `unique:N`: `thg_{tag ix}` as a `ThashC.G` without the distinct-keys conjunct. -/\n" ++
          s!"def th_{tag ix} : ThashC.G := thg_{tag ix}.toGU false\n\n"
    else if ix.field.reftype == .Bheap then
      let (k, kt) := sortKey d ix
      -- card `bheap-rest`: the `inscond`, when there is one
      let cd := bheapCond d ix
      let cf := if cd == bl true then "" else s!", cond := {pr cd}"
      s!"def bh_{tag ix} : BheapC.Bh := \{ c := ctx_{tag ix}, key := {k.quote}, kt := {pr kt}{cf} }\n\n"
    -- card `ptrary`
    -- card `ptrary-rest`: heap-like
    else if isHeapPtrary d ix then
      s!"def ph_{tag ix} : PtraryC.Ph := \{ c := ctx_{tag ix} }\n\n"
    else if ix.field.reftype == .Ptrary then
      s!"def pa_{tag ix} : PtraryC.Pa := \{ c := ctx_{tag ix}, uniq := {d.ptraryUnique ix.ownerName ix.field.name} }\n\n" ++
      -- card `t5c`: its sort
      (match sortOfIx d ix with
       | some so => s!"def so_{tag ix} : Sort.St := \{ c := ctx_{tag ix}, key := {so.key.quote}, kt := {pr so.kt}, sorttype := {so.sorttype.quote} }\n\n"
       | none => "")
    -- card `tier3-small`
    else if ix.field.reftype == .Bitfld then
      match bitfldOf d ix with
      | some b => s!"def bf_{tag ix} : Bitfld.Bf := \{ c := ctx_{tag ix}, src := {b.src.quote}, st := {pr b.st}, ft := {pr b.ft}, off := {b.off}, w := {b.w} }\n\n"
      | none => ""
    -- card `tier4`
    else if ix.field.reftype == .Charset then
      match charsetOf d ix with
      | some (_, _, rs) => s!"/-- The runs `{ix.ownerName}.{ix.field.name}`'s `dmmeta.charset` names. -/\ndef cs_{tag ix} : List (Nat × Nat) := {pr rs}\n\n"
      | none => ""
    -- card `tier5-triage`: a bit set, and a presence mask's members
    else if ix.field.reftype == .Val then
      match bitsetOf d ix with
      | some (b, ms) =>
        s!"def bs_{tag ix} : Bitset.Bs := \{ c := ctx_{tag ix}, t := {pr b.t} }\n\n" ++
        String.join (ms.zipIdx.map (fun (q, k) =>
          s!"def pm_{tag ix}_{k} : Pmask.Pm := \{ b := bs_{tag ix}, m := {q.m.quote}, bit := {q.bit}, nm := {q.nm.quote} }\n\n")) ++
        s!"def pms_{tag ix} : List Pmask.Pm := [{", ".intercalate (ms.zipIdx.map (fun (_, k) => s!"pm_{tag ix}_{k}"))}]\n\n"
      | none => ""
    -- card `t6a`
    else if ix.field.reftype == .Alias then
      match aliasOf d ix with
      | some a => s!"def al_{tag ix} : Alias.Al := \{ c := ctx_{tag ix}, src := {a.src.quote}, t := {pr a.t} }\n\n"
      | none => ""
    else if ix.field.reftype == .Delptr then
      match delptrOf d ix with
      | some q => s!"def dp_{tag ix} : Delptr.Dp := \{ c := ctx_{tag ix}, t := {pr q.t} }\n\n"
      | none => ""
    else "")))
  let xdecls := String.join (xrefs.map (fun (e, xs) =>
    String.join (xs.zipIdx.map (fun (x, k) => s!"def xr_{e}_{k} : XrefIx := {pr x}\n")) ++
    s!"/-- `{e}`'s indexes, in the order `{e}_XrefMaybe` visits them. -/\ndef xs_{e} : List XrefIx := [{", ".intercalate (xs.zipIdx.map (fun (_, k) => s!"xr_{e}_{k}"))}]\n\n"))
  -- card `t5c`
  let kdecls := String.join (kcs.map (fun cc => s!"/-- `{cc.name}`'s `ccmp`. -/\ndef cc_{cc.name} : Ccmp.Cc := {pr cc}\n\n"))
    -- card `t6a`: each ctype's defaults
    ++ String.join (ins.map (fun q => s!"/-- `{q.c.owner}`'s non-zero defaults. -/\ndef ini_{q.c.owner} : Init.In := {pr q}\n\n"))
  let sdecls := String.join (ssimCs.map (fun (c, t, fs) =>
    s!"/-- `{c}`'s `cfmt`: the tag and the readable fields. -/\ndef tag_{c} : List UInt8 := {pr t}\n\n" ++
    s!"def fmt_{c} : List Templates.Ssim.Fld := {pr fs}\n\n"))
  let fdecls := String.join (fcs.map (fun f =>   -- card `t5a`
    s!"/-- `{f.owner}.{f.fld}`'s `dmmeta.fconst` constants. -/\ndef fc_{fcTag f} : Fconst.Fc := {pr f}\n\n"))
  let mdecls := String.join (mgs.map (fun g =>   -- card `t6c`
    s!"/-- `{g.owner}`'s `dmmeta.lenfld` message. -/\ndef mg_{g.owner} : Msgs.Mg := {pr g}\n\n")) ++
    String.join (kfs.map (fun k => s!"/-- `{k.name}`'s `dmmeta.ckafka` codec. -/\ndef kc_{k.name} : Kafka.Kc := {pr k}\n\n"))
  let ldecls := String.join (lds.map (fun l =>   -- card `t6b`
    s!"/-- `{l.elem}`, a table a line can go into. -/\ndef ld_{l.elem} : SsimLoad.Ld := {pr l}\n\n")) ++
    String.join (fks.map (fun f =>
    s!"/-- `{f.owner}.{f.fld}`'s `dmmeta.fcmp`. -/\ndef fk_{f.owner}_{f.fld} : Fcmp.Fc := {pr f}\n\n")) ++
    String.join (kss.map (fun cs =>
    s!"/-- `{cs.name}`'s `ccmp`, with string fields. -/\ndef cs_{cs.name} : CcmpS.Cs := {pr cs}\n\n"))
  let extDecls :=
    String.join (lrus.map (fun (ix, cfg) =>
      s!"/-- `{ix.ownerName}.{ix.field.name}`'s `amcc.lru`. -/\ndef lru_{tag ix} : Lru.Cfg := \{ c := ctx_{tag ix}, agefld := {pr cfg.agefld}, maxfld := {pr cfg.maxfld}, del := {pr cfg.del} }\n\n")) ++
    String.join (winmms.map (fun (ix, mix, cfg) =>
      s!"/-- `{ix.ownerName}.{ix.field.name}`'s `amcc.winmm`. -/\ndef wm_{tag ix} : Winmm.Cfg := \{ c := ctx_{tag ix}, mc := ctx_{tag mix}, valfld := {cfg.valfld.quote}, vt := {pr cfg.vt}, isMax := {cfg.isMax} }\n\n")) ++
    String.join (wheels.map (fun (ix, lix, cfg) =>
      s!"/-- `{ix.ownerName}.{ix.field.name}`'s `amcc.wheel`. -/\ndef wh_{tag ix} : Wheel.Cfg := \{ c := ctx_{tag ix}, lc := ctx_{tag lix}, slots := {cfg.slots}, duefld := {cfg.duefld.quote}, nowfld := {cfg.nowfld.quote}, cntfld := {cfg.cntfld.quote} }\n\n")) ++
    String.join (rangemaps.map (fun (ix, cfg) =>
      s!"/-- `{ix.ownerName}.{ix.field.name}`'s `amcc.rangemap`. -/\ndef rm_{tag ix} : Rangemap.Cfg := \{ c := ctx_{tag ix}, lofld := {cfg.lofld.quote}, hifld := {cfg.hifld.quote}, vt := {pr cfg.vt}, del := {pr cfg.del} }\n\n"))
  let numbered := (List.range ps.length).zip ps
  let fieldSpec (x : XrefIx) : Option Nat :=
    numbered.findSome? (fun (k, pf) => if tag pf.ix == tag x.ix then some (k + 1) else none)
  let fieldSpec' (ix : Indexed) : Option Nat :=
    numbered.findSome? (fun (k, pf) => if tag pf.ix == tag ix then some (k + 1) else none)
  let xcov := (xrefs.filter (fun (_, xs) => xrefCovered xs)).zipIdx.map (fun ((e, xs), i) => (e, xs, ps.length + i + 1))
  let scov := ssimCs.zipIdx.map (fun ((c, _, fs), i) => (c, fs, ps.length + xcov.length + i + 1))
  -- card `cascdel`: one module per `Cascdel`, after the others
  let late : List (Indexed × String × String × String) :=
    (cascdelIxs d ixs).map (fun (ix, del) => (ix, "Cascdel", "cascading delete", cascdelSection d ix del)) ++
    (getOrCreateIxs d ixs).map (fun (ix, a) => (ix, "GetOrCreate", "find-or-create", getOrCreateSection ix a))
  let ccov := late.zipIdx.map (fun ((ix, op, what, txt), i) =>
    (ix, op, what, txt, ps.length + xcov.length + scov.length + i + 1))
  -- card `t5c`: one module per `ccmp` ctype, last
  let kcov := kcs.zipIdx.map (fun (cc, i) => (cc, ps.length + xcov.length + scov.length + ccov.length + i + 1))
  -- card `t5a`: one module per field with constants, last
  let fcov := fcs.zipIdx.map (fun (f, i) => (f, ps.length + xcov.length + scov.length + ccov.length + kcov.length + i + 1))
  -- card `t5b`: one module per `fdec`, `numstr`, `substr` field, after the others
  let tcov := (t5bItems d).zipIdx.map (fun (it, i) =>
    (it, ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + i + 1))
  -- card `t6a`: one module per ctype with an `Init`, last
  let icov := ins.zipIdx.map (fun (q, i) => (q, ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + tcov.length + i + 1))
  -- card `t6c`: one module per message, then one per Kafka ctype, last
  let base6 := ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + tcov.length + icov.length
  let mcov := mgs.zipIdx.map (fun (g, i) => (g, base6 + i + 1))
  let kfcov := kfs.zipIdx.map (fun (k, i) => (k, base6 + mcov.length + i + 1))
  -- card `t6b`: one module for the load functions, last
  let lcov : List Nat := if lds.isEmpty then [] else
    [ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + tcov.length + icov.length + mcov.length + kfcov.length + 1]
  let fkcov : List Nat := if fks.isEmpty && kss.isEmpty then [] else
    [ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + tcov.length + icov.length + mcov.length + kfcov.length + lcov.length + 1]
  let baseExt := ps.length + xcov.length + scov.length + ccov.length + kcov.length + fcov.length + tcov.length + icov.length + mcov.length + kfcov.length + lcov.length + fkcov.length
  let lrucov := lrus.zipIdx.map (fun ((ix, cfg), i) => (ix, cfg, baseExt + i + 1))
  let wmcov := winmms.zipIdx.map (fun ((ix, mix, cfg), i) => (ix, mix, cfg, baseExt + lrucov.length + i + 1))
  let whcov := wheels.zipIdx.map (fun ((ix, lix, cfg), i) => (ix, lix, cfg, baseExt + lrucov.length + wmcov.length + i + 1))
  let rmcov := rangemaps.zipIdx.map (fun ((ix, cfg), i) => (ix, cfg, baseExt + lrucov.length + wmcov.length + whcov.length + i + 1))
  let specOf (f : Ident) : Option Nat :=
    ((numbered.findSome? (fun (k, pf) => if pf.ops.any (fun (op, _, _) => f == pf.ix.ctx.fn op) then some (k + 1) else none)).orElse
      (fun _ => xcov.findSome? (fun (e, _, k) => if f == s!"{e}_XrefMaybe" || f == s!"{e}_Unxref" then some k else none))).orElse
      (fun _ => scov.findSome? (fun (c, fs, k) =>
        if f == s!"{c}_ReadStrptrMaybe" || f == s!"{c}_ReadFieldMaybe" || f == s!"{c}_Print" ||
          fs.any (fun fl => f == Templates.Ssim.fieldReadName c fl) then some k else none))
      |>.orElse (fun _ => ccov.findSome? (fun (ix, op, _, _, k) => if f == ix.ctx.fn op then some k else none))
      -- card `tier5-triage`: a presence mask's member functions, in the mask's module
      |>.orElse (fun _ => numbered.findSome? (fun (k, pf) => if (pmaskFns d pf).contains f then some (k + 1) else none))
      -- card `t5c`: a `ccmp` ctype's functions
      |>.orElse (fun _ => kcov.findSome? (fun (cc, k) => if (ccmpOps cc).any (fun (op, _) => f == cc.fn op) then some k else none))
      |>.orElse (fun _ => fcov.findSome? (fun (fc, k) => if (fconstFns fc).contains f then some k else none))   -- card `t5a`
      |>.orElse (fun _ => tcov.findSome? (fun (it, k) => if it.fns.contains f then some k else none))   -- card `t5b`
      |>.orElse (fun _ => icov.findSome? (fun (q, k) => if f == q.name then some k else none))   -- card `t6a`
      |>.orElse (fun _ => mcov.findSome? (fun (g, k) => if (msgsFns g).contains f then some k else none))   -- card `t6c`
      |>.orElse (fun _ => kfcov.findSome? (fun (kc, k) => if (kafkaFns kc).contains f then some k else none))
      |>.orElse (fun _ => lcov.findSome? (fun k => if (loadFns lroot lds).contains f then some k else none))   -- card `t6b`
      |>.orElse (fun _ => fkcov.findSome? (fun k => if ((fcmpFuns fks (!kss.isEmpty) ++ kss.flatMap CcmpS.funs).map (·.name)).contains f then some k else none))
      |>.orElse (fun _ => lrucov.findSome? (fun (_, cfg, k) => if ((Lru.funs cfg).map (·.name)).contains f then some k else none))
      |>.orElse (fun _ => wmcov.findSome? (fun (_, _, cfg, k) => if ((Winmm.funs cfg).map (·.name)).contains f then some k else none))
      |>.orElse (fun _ => whcov.findSome? (fun (_, _, cfg, k) => if ((Wheel.funs cfg).map (·.name)).contains f then some k else none))
      |>.orElse (fun _ => rmcov.findSome? (fun (_, cfg, k) => if ((Rangemap.funs cfg).map (·.name)).contains f then some k else none))
  let (structDecls, structExpr) :=
    if p.structs.length ≤ 4 then ("", pr p.structs)
    else
      let groups := chunkList 4 p.structs
      let (leafDefs, leafNames) := groups.zipIdx.foldl (fun (ds, ns) (grp, i) =>
        let nm := s!"structs_b_{i}"
        (ds ++ s!"def {nm} : List StructDef := {pr grp}\n\n", ns ++ [nm])) ("", [])
      let (combDefs, expr) := emitChunkedAppend "structs_c" "StructDef" leafNames
      (leafDefs ++ combDefs, expr)
  let (funChunkDecls, funsExpr) := emitChunkedAppend "funs" "FunDef" funText
  let (constDecls, constsField) :=
    if p.consts.isEmpty then ("", "")
    else if p.consts.length ≤ 16 then ("", s!"\n  , consts := {pr p.consts}")
    else
      let groups := chunkList 8 p.consts
      let (leafDefs, leafNames) := groups.zipIdx.foldl (fun (ds, ns) (grp, i) =>
        let nm := s!"consts_b_{i}"
        (ds ++ s!"def {nm} : List ConstDef := {pr grp}\n\n", ns ++ [nm])) ("", [])
      let (combDefs, expr) := emitChunkedAppend "consts_c" "ConstDef" leafNames
      (leafDefs ++ combDefs, s!"\n  , consts := {expr}")
  let defs := s!"import Amcc.Ssim.Schema
import Amcc.Gen.Schema
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeProof
import Amcc.Gen.RbtreeRest
import Amcc.Gen.TpoolProof
import Amcc.Gen.ThashInsert
import Amcc.Gen.ThashStr
import Amcc.Gen.ThashRest
import Amcc.Gen.OhashProof
import Amcc.Gen.PtrProof
import Amcc.Gen.InlaryProof
import Amcc.Gen.TaryWrite
import Amcc.Gen.EmptyProof
import Amcc.Gen.BheapProof
import Amcc.Gen.CursAI
import Amcc.Gen.CursT

/-!
# `{stem}`: the generated program

Generated by AMCC from `{stem}.ssim`, with `{stem}_gen.h` and `{stem}_gen.c`.
Do not edit.

`program` is the term the C was printed from: each field's functions are its
reftype's emitter applied to the field. `{M}Check` checks that it is what the
generator builds from `spec`, and that it is well-formed. The call
specifications are in `{M}Spec1` … (one module per proved field, all
imported by `{M}Specs`): each is the reftype's theorem, proved once for
every field, applied to the field and to `program`; the lookups it takes are
checked by `rfl`, an `Rbtree` field's names by `decide`. The list at the end
says which module covers each function, and which are not covered.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

/-- The spec, as written. -/
def spec : String := {specText.quote}

/-- The schema the spec reads to. -/
def schema : Dmmeta.Db := (Ssim.readDb spec).toOption.getD default

" ++ decls ++ xdecls ++ sdecls ++ kdecls ++ fdecls ++ String.join ((t5bItems d).map (·.decl)) ++ mdecls ++ ldecls ++ extDecls ++
structDecls ++
s!"/-- The structs, with the fields every emitter adds. -/
def structs : List StructDef :=
      {structExpr}

" ++ xfunDecls ++ funChunkDecls ++ constDecls ++
s!"/-- The program the C was printed from: each field's functions are its
reftype's emitter applied to the field, in the generator's order; the
cross-references' are written out. -/
def program : Program :=
  \{ structs := structs
  , globals := {pr p.globals}
  , funs :=
      {funsExpr}{constsField} }

/-! ## Every generated function

" ++ String.join (names.map (fun f =>
    let st := match template ps f, specOf f with
      | some (_, _, _, false), some k => s!" — call specification in `{M}Spec{k}`"
      | some (_, _, _, true), some k => s!" — internal; proved inside the call specifications of `{M}Spec{k}`"
      | none, some k => s!" — call specification in `{M}Spec{k}`"
      | _, _ =>
        if libSpec f != "" then s!" — library function; call specification `{libSpec f}`" else
        let atreeX := xrefs.any (fun (e, xs) => (f == s!"{e}_XrefMaybe" || f == s!"{e}_Unxref") &&
          xs.any (fun x => x.ix.field.reftype == Dmmeta.Reftype.Atree))
        if atreeX then " — not covered (one of its indexes is an `Atree`)" else " — not covered"
    s!"* `{f}` — {origin ixs f}{st}\n")) ++
s!"-/

end Generated.{stem}
"
  let extra (pf : Proved) : String :=
    if pf.rt == .Inlary then
      let js := (inlaryInner d ixs pf.ix).filterMap (fun j =>
        numbered.findSome? (fun (k, q) => if tag q.ix == tag j then some (k + 1) else none))
      "import Amcc.Gen.InlaryVarProof\n" ++   -- card `inlary-rest`
      String.join (js.eraseDups.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
        (if js.isEmpty then "" else "import Amcc.Gen.XrefIx\nimport Amcc.Gen.XrefBheap\nimport Amcc.Gen.XrefOhash\n")
    else if pf.rt == .Smallstr then
      "import Amcc.Gen.SmallstrProof\nimport Amcc.Gen.SmallstrStrptr\n"
    -- card `ptrary`: its proofs, and a pool's new row holding one empty
    -- card `ptrary-rest`: a heap-like one's proofs
    else if (pf.rt == .Ptrary || pf.rt == .Tpool) && ixs.any (isHeapPtrary d) then
      "import Amcc.Gen.PtraryHIns\n"
    else if pf.rt == .Ptrary || (pf.rt == .Tpool && ixs.any (·.field.reftype == .Ptrary)) then
      "import Amcc.Gen.PtraryProof\n"
    -- card `varlen`
    else if pf.rt == .Varlen then "import Amcc.Gen.VarlenProof\n"
    -- card `fbuf`
    else if pf.rt == .Fbuf then "import Amcc.Gen.FbufProof\n"
    else if pf.rt == .Lary then "import Amcc.Gen.LaryAlloc\n"   -- card `lary`
    else if pf.rt == .Tary then "import Amcc.Gen.TaryShift\nimport Amcc.Gen.TaryCopy\nimport Amcc.Gen.TarySpan\n"   -- card `tary-rest` (card `tier3-last`: and `TarySpan`)
    else if pf.rt == .Bheap then "import Amcc.Gen.BheapSet\n"   -- card `bheap-rest`
    else if pf.rt == .Bitfld then "import Amcc.Gen.BitfldProof\n"   -- card `tier3-small`
    else if pf.rt == .Charset then "import Amcc.Gen.CharsetProof\n"   -- card `tier4`
    else if pf.rt == .Val then "import Amcc.Gen.BitsetProof\nimport Amcc.Gen.BitcursProof\n"   -- card `tier5-triage` (card `t6a`)
    else if pf.rt == .Alias then "import Amcc.Gen.AliasProof\n"   -- card `t6a`
    else if pf.rt == .Delptr then "import Amcc.Gen.DelptrProof\n"   -- card `t6a`
    else if pf.rt == .Ptr && ptrIndexed d pf.ix then "import Amcc.Gen.PtrIx\n"   -- card `tier3-small`
    else if pf.rt == .Ufind then "import Amcc.Gen.UfindProof\n"   -- card `ufind`
    else ""
  let specs := numbered.map (fun (k, pf) =>
    (s!"{M}Spec{k + 1}.lean", s!"import {pre}.{M}
" ++ extra pf ++ (if (sortOfIx d pf.ix).isSome then "import Amcc.Gen.SortProof\n" else "") ++ s!"

/-!
# `{stem}`: `{pf.ix.ownerName}.{pf.ix.field.name}` (`{pf.rt.name}`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ sectionOf d ixs pf ++ s!"end Generated.{stem}
"))
  let poolsOf (e : Ident) : List (Nat × String) := numbered.filterMap (fun (k, pf) =>
    if pf.rt == .Tpool && pf.ix.ctx.elem == e then some (k + 1, tag pf.ix) else none)
  let xspecs := xcov.map (fun (e, xs, k) =>
    (s!"{M}Spec{k}.lean", String.join (((xs.filterMap fieldSpec) ++ (poolsOf e).map (·.1)).eraseDups.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.XrefIx
import Amcc.Gen.XrefBheap
import Amcc.Gen.XrefOhash
import Amcc.Gen.DeleteProof

/-!
# `{stem}`: `{e}`'s cross-references (`xref`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ xrefSection d e xs ((poolsOf e).map (·.2)) ++ s!"end Generated.{stem}
"))
  let sspecs := scov.map (fun (c, fs, k) =>
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.SsimPrint

/-!
# `{stem}`: `{c}` read from one ssim line and printed as one (`cfmt`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ ssimSection c fs ++ s!"end Generated.{stem}
"))
  let cspecs := ccov.map (fun (ix, op, what, txt, k) =>
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ String.join ((fieldSpec' ix).toList.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.CascdelProof
import Amcc.Gen.CascdelBheap

/-!
# `{stem}`: `{ix.ownerName}.{ix.field.name}`'s {what} (`{op}`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ txt ++ s!"end Generated.{stem}
"))
  let kspecs := kcov.map (fun (cc, k) =>
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.CcmpProof

/-!
# `{stem}`: `{cc.name}` compared field by field (`ccmp`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ ccmpSection cc ++ s!"end Generated.{stem}
"))
  let fspecs := fcov.map (fun (f, k) =>   -- card `t5a`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.FconstProof

/-!
# `{stem}`: `{f.owner}.{f.fld}`'s named values (`Fconst`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ fconstSection f ++ s!"end Generated.{stem}
"))
  let tspecs := tcov.map (fun (it, k) =>   -- card `t5b`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.T5bProof

/-!
# `{stem}`: {it.title}, stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

/-! ## {it.title} (card `t5b`) -/

" ++ it.body ++ s!"end Generated.{stem}
"))
  let ispecs := icov.map (fun (q, k) =>   -- card `t6a`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.InitProof

/-!
# `{stem}`: `{q.c.owner}`'s defaults (`Init`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ initSection q ++ s!"end Generated.{stem}
"))
  let mspecs := mcov.map (fun (g, k) =>   -- card `t6c`
    let cmod := match g.opt with
      | some op => (scov.find? (fun (x : CSubset.Ident × List Templates.Ssim.Fld × Nat) => x.1 == op.arg)).map
          (fun (x : CSubset.Ident × List Templates.Ssim.Fld × Nat) => s!"import {pre}.{M}Spec{x.2.2}\n")
      | none => none
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ cmod.getD "" ++ s!"import Amcc.Gen.MsgsProof

/-!
# `{stem}`: `{g.owner}`, a length-framed message (`dmmeta.lenfld`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ msgsSection g ++ s!"end Generated.{stem}
"))
  let kfspecs := kfcov.map (fun (kc, k) =>   -- card `t6c`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.KafkaProof

/-!
# `{stem}`: `{kc.name}`'s Kafka codec (`dmmeta.ckafka`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ kafkaSection kc ++ s!"end Generated.{stem}
"))
  let lspecs := lcov.map (fun k =>   -- card `t6b`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.SsimLoadProof

/-!
# `{stem}`: lines into new rows (`ssim-load`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ loadSection lroot lds ++ s!"end Generated.{stem}
"))
  let fkspecs := fkcov.map (fun k =>   -- card `t6b`
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}
import Amcc.Gen.FcmpProof
import Amcc.Gen.CcmpSProof

/-!
# `{stem}`: string fields compared (`fcmp`), stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ fcmpSection fks kss ++ s!"end Generated.{stem}
"))
  let lruspecs := lrucov.map (fun (ix, cfg, k) =>
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ String.join ((fieldSpec' ix).toList.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.LruProof

/-!
# `{stem}`: `{ix.ownerName}.{ix.field.name}`'s `amcc.lru`, stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ lruSection ix cfg ++ s!"end Generated.{stem}
"))
  let wmspecs := wmcov.map (fun (ix, mix, _, k) =>
    let deps := ((fieldSpec' ix).toList ++ (fieldSpec' mix).toList).eraseDups
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ String.join (deps.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.WinmmProof

/-!
# `{stem}`: `{ix.ownerName}.{ix.field.name}`'s `amcc.winmm`, stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ winmmSection ix mix ++ s!"end Generated.{stem}
"))
  let whspecs := whcov.map (fun (ix, lix, _, k) =>
    let deps := ((fieldSpec' ix).toList ++ (fieldSpec' lix).toList).eraseDups
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ String.join (deps.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.WheelProof

/-!
# `{stem}`: `{ix.ownerName}.{ix.field.name}`'s `amcc.wheel`, stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ wheelSection ix lix ++ s!"end Generated.{stem}
"))
  let rmspecs := rmcov.map (fun (ix, cfg, k) =>
    (s!"{M}Spec{k}.lean", s!"import {pre}.{M}\n" ++ String.join ((fieldSpec' ix).toList.map (fun j => s!"import {pre}.{M}Spec{j}\n")) ++
      s!"import Amcc.Gen.RangemapProof

/-!
# `{stem}`: `{ix.ownerName}.{ix.field.name}`'s `amcc.rangemap`, stated

Generated by AMCC. Do not edit.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

" ++ rangemapSection ix cfg ++ s!"end Generated.{stem}
"))
  let index := String.join ((List.range (baseExt + lrucov.length + wmcov.length + whcov.length + rmcov.length)).map (fun k => s!"import {pre}.{M}Spec{k + 1}\n")) ++
    s!"
/-! # `{stem}`: every call specification (generated by AMCC; do not edit) -/
"
  [(s!"{M}.lean", defs)] ++ specs ++ xspecs ++ sspecs ++ cspecs ++ kspecs ++ fspecs ++ tspecs ++ ispecs ++ mspecs ++ kfspecs ++ lspecs ++ fkspecs ++ lruspecs ++ wmspecs ++ whspecs ++ rmspecs ++ [(s!"{M}Specs.lean", index), (s!"{M}Check.lean", emitCheck stem p pre),
    (s!"{M}View.lean", viewFile stem pre d ixs), (s!"{M}Store.lean", storeFile stem pre d p ixs),
    (s!"{M}Model.lean", modelFile stem pre d ixs)]

end Amcc.Gen.Statements
