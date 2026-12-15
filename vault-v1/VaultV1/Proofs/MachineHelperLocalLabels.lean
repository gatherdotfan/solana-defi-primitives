import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramEndToEnd
open VaultV1.Proofs.ArtifactMachine
namespace VaultV1.Proofs.MachineHelperLocalLabels
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : helperCerts.all (fun fc =>
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  checkLabels code code 0) = true := by decide_cbv

end VaultV1.Proofs.MachineHelperLocalLabels
