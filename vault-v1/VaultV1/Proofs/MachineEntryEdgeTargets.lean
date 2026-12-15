import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramEdgeRefinement
namespace VaultV1.Proofs.MachineEntryEdgeTargets
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem source : (entryCert.func.blocks.toList.all fun b =>
    b.term.edges.all fun edge =>
      match findBlock? entryCert.func.blocks.toList edge.1 with
      | none => false
      | some tb => decide (TargetChecks entryCert b tb edge.2)) = true := by decide_cbv
theorem ordered : (entryCert.alloc.orderedBlocks.toList.all fun b =>
    b.term.edges.all fun edge =>
      match findBlock? entryCert.func.blocks.toList edge.1 with
      | none => false
      | some tb => decide (TargetChecks entryCert b tb edge.2)) = true := by decide_cbv
end VaultV1.Proofs.MachineEntryEdgeTargets
