import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineLowerStructure
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem helpers : target.helpers.toList.all
    (checkLoweredFunc target.helpers.toList false) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerStructure
