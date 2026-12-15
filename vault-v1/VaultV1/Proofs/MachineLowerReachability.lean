import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerReachability
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem entry : checkNoReachableUnreach target.entry = true := by decide_cbv
theorem helpers : target.helpers.toList.all checkNoReachableUnreach = true := by decide_cbv
end VaultV1.Proofs.MachineLowerReachability
