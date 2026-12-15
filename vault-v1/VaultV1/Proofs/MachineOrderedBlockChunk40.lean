import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlockChunk40
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_40_49 : ((entryCert.alloc.orderedBlocks.toList.drop 40 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_50_59 : ((entryCert.alloc.orderedBlocks.toList.drop 50 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_60_69 : ((entryCert.alloc.orderedBlocks.toList.drop 60 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_70_79 : ((entryCert.alloc.orderedBlocks.toList.drop 70 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineOrderedBlockChunk40
