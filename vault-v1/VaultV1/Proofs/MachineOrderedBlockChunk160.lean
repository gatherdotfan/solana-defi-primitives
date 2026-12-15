import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlockChunk160
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_count : entryCert.alloc.orderedBlocks.size = 179 := by decide_cbv
theorem block_160_169 : ((entryCert.alloc.orderedBlocks.toList.drop 160 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_170_178 : ((entryCert.alloc.orderedBlocks.toList.drop 170 |>.take 9).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineOrderedBlockChunk160
