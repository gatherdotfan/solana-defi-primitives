import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineEntryBlockChunk160
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem block_count : entryCert.func.blocks.size = 179 := by decide_cbv
theorem block_160_169 : ((entryCert.func.blocks.toList.drop 160 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_170_178 : ((entryCert.func.blocks.toList.drop 170 |>.take 9).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineEntryBlockChunk160
