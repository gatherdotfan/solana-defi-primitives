import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlockChunk80
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_80_89 : ((entryCert.alloc.orderedBlocks.toList.drop 80 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_90_99 : ((entryCert.alloc.orderedBlocks.toList.drop 90 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_100_109 : ((entryCert.alloc.orderedBlocks.toList.drop 100 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_110_119 : ((entryCert.alloc.orderedBlocks.toList.drop 110 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineOrderedBlockChunk80
