import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineHelperIdentity
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked :
    helperCerts.length == program.helpers.size &&
    (List.zip helperCerts program.helpers.toList).all (fun (hc, hf) =>
      hc.func.name == hf.name &&
      hc.func.labelPrefix == hf.labelPrefix &&
      hc.func.params == hf.params &&
      blocksLookupEquiv hc.func.blocks.toList hf.blocks.toList &&
      hc.func.stackAllocBytes == hf.stackAllocBytes) = true := by
  decide_cbv
end VaultV1.Proofs.MachineHelperIdentity
