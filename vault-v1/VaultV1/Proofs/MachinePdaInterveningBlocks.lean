import VaultV1.Proofs.MachinePdaDescriptorAfterFirst
import VaultV1.Proofs.MachineExtendedParserMemory

open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaInterveningBlocks
open ArtifactMachine

/-- The two entry blocks between the Squads PDA calls contain only ordinary
reads and calls to the certified read-only parser helper. -/
theorem checked : program.entry.blocks.toList.all (fun b =>
    if b.id == 290 || b.id == 292 then
      b.stmts.toList.all MachineExtendedParserMemory.readonly else true) = true := by
  decide +kernel

theorem block_memory {b : Block} {fuel : Nat} {ir post : IRState}
    {env final : SvmMeta}
    (member : b ∈ program.entry.blocks.toList)
    (selected : b.id = 290 ∨ b.id = 292)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      b.stmts.toList ir env = some (post,final)) :
    post.mem = ir.mem := by
  have atBlock := List.all_eq_true.mp checked b member
  have read : b.stmts.toList.all MachineExtendedParserMemory.readonly = true := by
    rcases selected with first | second
    · simpa [first] using atBlock
    · simpa [second] using atBlock
  exact MachineExtendedParserMemory.statements fuel b.stmts.toList ir post env final
    (List.all_eq_true.mp read) run

end VaultV1.Proofs.MachinePdaInterveningBlocks
