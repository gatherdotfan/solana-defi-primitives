import VaultV1.Proofs.ArtifactMachine
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ProgramEdgeRefinement
namespace VaultV1.Proofs.MachineEntryPrologueMove
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : prologueCode VaultV1.Proofs.ArtifactMachine.entryCert = [.alu64Reg .mov .r6 .r1] := by decide_cbv
end VaultV1.Proofs.MachineEntryPrologueMove
