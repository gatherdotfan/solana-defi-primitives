import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts
namespace VaultV1.Proofs.MachineLowerNodeChunk
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem first_four : ((certificate.nodes.toList.take 4).all fun n =>
    validateLowerNodeABICert (computeRegFacts target) [] context n &&
    checkABICoreFactsCert (computeRegFacts target) [] context n) = true := by decide +kernel
end VaultV1.Proofs.MachineLowerNodeChunk
