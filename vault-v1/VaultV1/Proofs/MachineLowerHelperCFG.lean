import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerHelperCFG
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : (target.helpers.toList.all fun h =>
    checkBlocksCFG h.params h.blocks.toList) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerHelperCFG
