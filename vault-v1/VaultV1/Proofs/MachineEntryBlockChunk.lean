import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.ProgramEdgeRefinement
namespace VaultV1.Proofs.MachineEntryBlockChunk
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem first : ((entryCert.func.blocks.toList.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem second : ((entryCert.func.blocks.toList.drop 10 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_20_29 : ((entryCert.func.blocks.toList.drop 20 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
theorem block_30_39 : ((entryCert.func.blocks.toList.drop 30 |>.take 10).all fun b =>
    checkBlockWithCalls program entryCert b) = true := by decide_cbv
end VaultV1.Proofs.MachineEntryBlockChunk
