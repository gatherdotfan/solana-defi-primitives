import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlockChunk120
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_120_129 : ((entryCert.alloc.orderedBlocks.toList.drop 120 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_130_139 : ((entryCert.alloc.orderedBlocks.toList.drop 130 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_140_149 : ((entryCert.alloc.orderedBlocks.toList.drop 140 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_150_159 : ((entryCert.alloc.orderedBlocks.toList.drop 150 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineOrderedBlockChunk120
