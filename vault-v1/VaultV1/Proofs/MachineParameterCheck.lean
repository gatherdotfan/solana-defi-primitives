import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineParameterCheck
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

theorem entry_parameters : checkParameters entryCert = true := by decide_cbv
end VaultV1.Proofs.MachineParameterCheck
