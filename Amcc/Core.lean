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
import Amcc.CSubset.SpanChecks
import Amcc.CSubset.Span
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
import Amcc.Codegen.SpanC
import Amcc.Codegen.IntC
import Amcc.Codegen.CSem
import Amcc.Codegen.CRep
import Amcc.Codegen.CCompileProof
import Amcc.Codegen.PrintParseProof
import Amcc.Codegen.FastCheck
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
import Amcc.Gen.ThashC
import Amcc.Gen.ThashFind
import Amcc.Gen.ThashRemove
import Amcc.Gen.ThashGrow
import Amcc.Gen.ThashInsert
import Amcc.Gen.PtrProof
import Amcc.Gen.BitfldProof
import Amcc.Gen.BitsetProof
import Amcc.Gen.CcmpProof
import Amcc.Gen.SortProof
import Amcc.Gen.T5bProof
import Amcc.Gen.InlaryProof
import Amcc.Gen.InlaryVarProof
import Amcc.Gen.TaryC
import Amcc.Gen.TaryGrow
import Amcc.Gen.TaryWrite
import Amcc.Gen.LaryAlloc
import Amcc.Gen.TaryShift
import Amcc.Gen.TaryCopy
import Amcc.Gen.TarySpan   -- card `tier3-last`
import Amcc.Gen.CascdelProof
import Amcc.Gen.CascdelBheap   -- card `tier3-last`
import Amcc.Gen.EmptyProof
import Amcc.Gen.OhashProof
import Amcc.Gen.OhashInsRoom
import Amcc.Gen.XrefOhash
import Amcc.Gen.DeleteProof
import Amcc.Gen.BheapModel
import Amcc.Gen.BheapC
import Amcc.Gen.BheapUp
import Amcc.Gen.BheapDown
import Amcc.Gen.BheapGrow
import Amcc.Gen.BheapIns
import Amcc.Gen.BheapInsCore
import Amcc.Gen.BheapRem
import Amcc.Gen.BheapProof
import Amcc.Gen.XrefBheap
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeModel
import Amcc.Gen.RbtreeSide
import Amcc.Gen.RbtreeC
import Amcc.Gen.RbtreeProof
import Amcc.Logic.Path
import Amcc.Gen.Thash
import Amcc.Gen.Seq
import Amcc.Gen.Schema
import Amcc.Gen.Fuzz
import Amcc.Gen.SpanFuzz
import Amcc.Gen.SpanLib
import Amcc.Gen.SpanLibFuzz
import Amcc.Gen.BitLib
import Amcc.Gen.BitLibProof
import Amcc.Gen.BitLibFuzz
import Amcc.Gen.Lru
import Amcc.Gen.LruProof
import Amcc.Gen.Winmm
import Amcc.Gen.WinmmProof
import Amcc.Gen.Wheel
import Amcc.Gen.WheelProof
import Amcc.Gen.Rangemap
import Amcc.Gen.RangemapProof
import Amcc.Gen.Ufind
import Amcc.Gen.UfindProof
import Amcc.Gen.SsimFuzz
import Amcc.Gen.SsimProof
import Amcc.Gen.SsimPrint
import Amcc.Gen.Fconst
import Amcc.Gen.FconstProof
import Amcc.Gen.Alias
import Amcc.Gen.AliasProof
import Amcc.Gen.Delptr
import Amcc.Gen.DelptrProof
import Amcc.Gen.Init
import Amcc.Gen.InitProof
import Amcc.Gen.Bitcurs
import Amcc.Gen.BitcursProof
-- card `t6c`
import Amcc.Gen.MsgsProof
import Amcc.Gen.KafkaProof
import Amcc.Gen.SsimLoad   -- card `t6b`
import Amcc.Gen.SsimLoadProof   -- card `t6b`
import Amcc.Gen.Fcmp   -- card `t6b`
import Amcc.Gen.FcmpProof   -- card `t6b`
import Amcc.Gen.CcmpS   -- card `t6b`
import Amcc.Gen.CcmpSProof   -- card `t6b`
import Amcc.Gen.SmallstrStrptr
import Amcc.Gen.SmallstrStrptrChecks
-- card `varlen`
import Amcc.Gen.VarlenProof
-- card `fbuf`
import Amcc.Gen.FbufProof
-- card `tier4`
import Amcc.Gen.RbtreeRest
import Amcc.Gen.CharsetProof
import Amcc.Gen.Statements
import Amcc.Gen.Manifest
import Amcc.Gen.C17Safety

/-!
# Everything but the schemas' generated Lean files

The `amcc` executable is built from this (`Main.lean`), not from `Amcc`: the
schemas' Lean files (`Amcc/Generated/`) are what `amcc` writes, so the tool
must build while they are stale. `Amcc.lean`, the build closure, imports
this and them; a new module goes here.
-/
