import VaultV1.Proofs.MachineHelperPrologues
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineHelperBodies
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : helperCerts.all (checkFunction program) = true := by decide_cbv
end VaultV1.Proofs.MachineHelperBodies
