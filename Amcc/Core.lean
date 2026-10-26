import Amcc.Spec.Algebra
import Amcc.Spec.Pool
import Amcc.Spec.Table
import Amcc.CSubset.Syntax
import Amcc.CSubset.Examples
import Amcc.CSubset.Value
import Amcc.CSubset.Eval
import Amcc.CSubset.Calls
import Amcc.CSubset.Chain
import Amcc.CSubset.Wf
import Amcc.CSubset.WfChecks
import Amcc.CSubset.SmallStep
import Amcc.CSubset.Sanity
import Amcc.CSubset.AllocChecks
import Amcc.Alloc
import Amcc.Logic.DbSimp
import Amcc.Logic.Basic
import Amcc.Logic.Frame
import Amcc.Logic.Fresh
import Amcc.Logic.Footprint
import Amcc.Lens
import Amcc.Containers.Basic
import Amcc.Containers.HashIdx.Ptr
import Amcc.Containers.HashIdx.Model
import Amcc.Containers.HashIdx.Template
import Amcc.Containers.HashIdx.Proof
import Amcc.Containers.HashIdx.Grow
import Amcc.Containers.HashIdx.Footprint
import Amcc.Containers.HashIdx.GrowProof
import Amcc.Containers.HashIdx.Checks
import Amcc.Schema
import Amcc.Dmmeta
import Amcc.Interface
import Amcc.Templates.ArrayTable
import Amcc.Templates.ArrayTableWf
import Amcc.Templates.ArrayTableFind
import Amcc.Templates.ArrayTableErase
import Amcc.Templates.ArrayTableInsert
import Amcc.Templates.Layout
import Amcc.Templates.LayoutWf
import Amcc.Templates.NameWf
import Amcc.Templates.Pool
import Amcc.Templates.Upptr
import Amcc.Templates.UpptrWf
import Amcc.Templates.Smallstr
import Amcc.Templates.SmallstrWf
import Amcc.Spec.Rbtree
import Amcc.Templates.Lary
import Amcc.Templates.Cursor
import Amcc.Templates.Xref
import Amcc.Templates.SerDe
import Amcc.Templates.SsimDb
import Amcc.Templates.Msgcurs
import Amcc.Templates.Opt
import Amcc.Templates.ArrayTableChecks
import Amcc.Ssim.Tuple
import Amcc.Ssim.Schema
import Amcc.Ssim.Conformance
import Amcc.Ssim.Checks
import Amcc.Codegen.Split
import Amcc.Codegen.Print
import Amcc.Codegen.PrintChecks
import Amcc.Codegen.Parse
import Amcc.Codegen.ParseChecks
import Amcc.Gen.Basic
import Amcc.Gen.Llist
import Amcc.Logic.Loop
import Amcc.Logic.Ex
import Amcc.Gen.LlistModel
import Amcc.Gen.Calls
import Amcc.Gen.ZeroProof
import Amcc.Gen.TpoolProof
import Amcc.Gen.XrefProof
import Amcc.Gen.XrefIx
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeModel
import Amcc.Gen.RbtreeSide
import Amcc.Gen.RbtreeC
import Amcc.Gen.RbtreeProof
import Amcc.Logic.Path
import Amcc.Gen.Atree
import Amcc.Gen.Thash
import Amcc.Gen.Seq
import Amcc.Gen.Schema
import Amcc.Gen.Fuzz
import Amcc.Gen.Statements

/-!
# Everything but the schemas' generated Lean files

The `amcc` executable is built from this (`Main.lean`), not from `Amcc`: the
schemas' Lean files (`Amcc/Generated/`) are what `amcc` writes, so the tool
must build while they are stale. `Amcc.lean`, the build closure, imports
this and them; a new module goes here.
-/
