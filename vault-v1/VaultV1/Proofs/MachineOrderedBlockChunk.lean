import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlockChunk
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_0_9 : ((entryCert.alloc.orderedBlocks.toList.drop 0 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_10_19 : ((entryCert.alloc.orderedBlocks.toList.drop 10 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_20_29 : ((entryCert.alloc.orderedBlocks.toList.drop 20 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_30_39 : ((entryCert.alloc.orderedBlocks.toList.drop 30 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineOrderedBlockChunk
