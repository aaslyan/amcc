import Amcc.Generated.Round1
import Amcc.Codegen.FastCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace Generated.round1

theorem c17_wf_ok : program.wf = true :=
  Codegen.FastCheck.wf_of_wfFast (by decide)

theorem c17_safety_ok : Codegen.CCompileProof.C17Ok program = true :=
  Codegen.FastCheck.c17Ok_of_wf_and_extra c17_wf_ok (by decide)

theorem c17_readback_ok :
    ∃ q, (q = program ∨ q = Codegen.PrintParseProof.normU8Band program) ∧
      q.wf = true ∧
      Codegen.CCompileProof.C17Ok q = true ∧
      (∀ d m fn args, Amcc.Logic.callAt q d m fn args = Amcc.Logic.callAt program d m fn args) ∧
      Codegen.Parse.program2 q.hosts
        (Codegen.Parse.headerBody (Codegen.header program))
        (Codegen.Parse.implBody q.structs (Codegen.impl program)) = some q := by
  first
  | exact Codegen.FastCheck.program2_print_roundtrip_any_direct c17_wf_ok c17_safety_ok (by decide)
  | exact Codegen.FastCheck.program2_print_roundtrip_any_norm c17_wf_ok c17_safety_ok (by decide)

end Generated.round1
