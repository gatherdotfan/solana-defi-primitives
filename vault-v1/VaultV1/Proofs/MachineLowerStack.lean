import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerStack
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem entry : checkBlocksStackBounds (alignedBaseStack target.entry.stackAllocBytes)
    target.entry.blocks.toList = true := by decide_cbv
theorem helpers : (target.helpers.toList.all fun h =>
    checkBlocksStackBounds (alignedBaseStack h.stackAllocBytes) h.blocks.toList) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerStack
