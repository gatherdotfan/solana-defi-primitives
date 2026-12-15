import VaultV1.Proofs.MachineEntryBlocksAll
import VaultV1.Proofs.MachineOrderedBlocksAll
import VaultV1.Proofs.MachineParameterCheck
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.ProgramEdgeRefinement
namespace VaultV1.Proofs.MachineEntryFunctionComposition
open ArtifactMachine
theorem checked
    (edges : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (checkEdgeRefinement entryCert) = true) :
    checkFunction program entryCert = true := by
  have bodies : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (checkBlockWithCalls program entryCert) = true := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨MachineEntryBlocksAll.checked, MachineOrderedBlocksAll.checked⟩
  have blocks : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b => checkBlockWithCalls program entryCert b && checkEdgeRefinement entryCert b) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    exact Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mp bodies b hb, List.all_eq_true.mp edges b hb⟩
  simp only [checkFunction, MachineParameterCheck.entry_parameters, Bool.true_and]
  exact blocks
end VaultV1.Proofs.MachineEntryFunctionComposition
