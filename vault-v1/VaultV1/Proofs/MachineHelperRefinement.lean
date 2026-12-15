import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineHelperRefinement
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked :
    (List.zip helperCerts program.helpers.toList).all (fun (hc, hf) =>
      validateFuncRefinementFull program.helpers.toList hf hc.alloc hc.inCert hc.outCert) = true := by
  decide_cbv
end VaultV1.Proofs.MachineHelperRefinement
