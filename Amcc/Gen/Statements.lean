import Amcc.Gen.Schema
import Amcc.Ssim.Schema

/-!
# The schema's Lean file

`amcc --ssim <spec> --out <dir>` writes `<stem>_gen.lean` next to the C: what
a client cites about the generated functions (`docs/METHODOLOGY.md` §5). It
holds **instantiations only**, and `lake build` checks it:

* `program`, the generated program written out: each function of a proved
  reftype as its template applied to its field (`Llist.insertDef ctx`), every
  other function as a literal term. A `#guard` checks it is the program
  `genSchema` builds from the spec — the one the C was printed from
  (`amcc --parse-back` checks the files against that).
* per field of a proved reftype: its `FieldCtx`; that each of its functions is what `program` holds under its
  name (`rfl`, a walk comparing names); and each call specification, the
  reftype's theorem applied to the field, the program and those facts.

Nothing in it is a proof about this schema beyond `rfl`; if one
were needed, the generic theorem would be missing something.

`program` is written out rather than defined as `genSchema schema` because the
kernel cannot unfold `genSchema` (it reads the spec through `partial`
functions), so `rfl` could not see which term a name looks up.
-/

namespace Amcc.Gen.Statements

open CSubset

/-- `Llist`'s templates: an operation, the definition that builds it. -/
def llistOps : List (String × String) :=
  [("Insert", "insertDef"), ("Remove", "removeDef"), ("First", "firstDef"), ("Last", "lastDef"),
   ("Next", "nextDef"), ("Prev", "prevDef"), ("RemoveFirst", "removeFirstDef"), ("InLlistQ", "inQDef"),
   ("N", "nDef"), ("EmptyQ", "emptyQDef")]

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
  , ("InLlistQ", "rep_inQ", false, ["InLlistQ"]) ]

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
  , ("Find", "Rbtree.findDef T.c T.key T.kt", false) ]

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
  , ("FirstGe", "rep_firstGe", ["!V", "!N", "FirstGe"]), ("Find", "rep_find", ["!V", "!N", "Find"]) ]

def pr {α : Type} [Repr α] (a : α) : String := (repr a).pretty 1000000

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
    | .Rbtree => some ⟨ix, .Rbtree, rbtreeOps.map (fun (op, tm, i) => (op, tm.replace "T." s!"tr_{t}.", i))⟩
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

/-- The file's text. -/
def emit (stem specText : String) (d0 : Dmmeta.Db) (p : Program) : String :=
  let d := d0.layoutSorted.withBuiltins
  let ixs := indexedFields d
  let ps := proved d ixs
  let names := p.funs.map (·.name)
  let funText := p.funs.map (fun fd => match template ps fd.name with
    | some (_, _, tm, _) => tm
    | none => s!"({pr fd})")
  let decls := String.join (ps.map (fun pf => match pf.rt with
    | .Rbtree =>
      let (k, kt) := sortKey d pf.ix
      s!"/-- `{pf.ix.ownerName}.{pf.ix.field.name}`, an `Rbtree`. -/\ndef tr_{tag pf.ix} : RbtreeC.Tr := \{ c := {pr pf.ix.ctx}, key := {k.quote}, kt := {pr kt} }\n\n"
    | _ => s!"/-- `{pf.ix.ownerName}.{pf.ix.field.name}`, a `Llist`. -/\ndef ctx_{tag pf.ix} : FieldCtx := {pr pf.ix.ctx}\n\n"))
  let sections := String.join (ps.map (fun pf => match pf.rt with
    | .Rbtree => rbtreeSection pf
    | _ => llistSection pf))
  s!"import Amcc.Ssim.Schema
import Amcc.Gen.Schema
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeProof

/-!
# `{stem}`: the generated functions, stated

Generated by AMCC from `{stem}.ssim`, with `{stem}_gen.h` and `{stem}_gen.c`.
Do not edit.

`program` is the term the C was printed from, each function of a proved
reftype written as its template applied to its field. Each call
specification below is the reftype's theorem, proved once for every field,
applied to the field and to `program`; the lookups it takes are checked here
by `rfl`, and an `Rbtree` field's names (its sort key against the generated
fields) by `decide`. The list at the end says which functions are not proved
yet.
-/

set_option maxRecDepth 100000

namespace Generated.{stem}

open CSubset Amcc.Gen Amcc.Logic

/-- The spec, as written. -/
def spec : String := {specText.quote}

/-- The schema the spec reads to. -/
def schema : Dmmeta.Db := (Ssim.readDb spec).toOption.getD default

" ++ decls ++
s!"/-- The program the C was printed from. -/
def program : Program :=
  \{ structs := {pr p.structs}
  , globals := {pr p.globals}
  , funs := [
      {",\n      ".intercalate funText}] }

-- The spec reads and is accepted; `program` is what the generator builds from
-- it, and it is well-formed. checked by: `lake build`
#guard (Ssim.readDb spec).isOk
#guard Dmmeta.check schema.layoutSorted == []
#guard program == (Amcc.Gen.genSchema schema).toOption.getD default
#guard CSubset.Wf.check program == []

-- The generated functions, in the order of the C. checked by: `lake build`
#guard program.funs.map (·.name) == {repr names}

" ++ sections ++
"/-! ## Every generated function

" ++ String.join (names.map (fun f =>
    let st := match template ps f with
      | some (_, _, _, false) => " — call specification above"
      | some (_, _, _, true) => " — internal; proved inside the call specifications that call it"
      | none => " — not proved yet"
    s!"* `{f}` — {origin ixs f}{st}\n")) ++
s!"-/

end Generated.{stem}
"

end Amcc.Gen.Statements
