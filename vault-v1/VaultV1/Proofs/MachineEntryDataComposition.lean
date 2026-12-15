import VaultV1.Proofs.MachineEntryEdgeDataLocal
import VaultV1.Proofs.MachineEntryEdgeTargets
open LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement
namespace VaultV1.Proofs.MachineEntryDataComposition
open ArtifactMachine

theorem checked
    (labels : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b => b.term.edges.all fun edge =>
        (findLabelIdx (generateFuncCodeWithAlloc entryCert.func entryCert.alloc)
          (blockLabel entryCert.func edge.1)).isSome) = true) :
    (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (checkDataRefinement entryCert) = true := by
  have hlocal : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b =>
        let live := liveAtTerm entryCert b
        live.all (vregLocValid (alignedBaseStack entryCert.func.stackAllocBytes)
          entryCert.alloc.totalStackBytes entryCert.alloc) &&
        b.term.usedRegs.toList.all (fun v => live.contains v) &&
        (operandCode entryCert.alloc b.term).all moveInsn) = true := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨MachineEntryEdgeDataLocal.source, MachineEntryEdgeDataLocal.ordered⟩
  have structural : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b => b.term.edges.all fun edge =>
        match findBlock? entryCert.func.blocks.toList edge.1 with
        | none => false
        | some tb => decide (TargetChecks entryCert b tb edge.2)) = true := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨MachineEntryEdgeTargets.source, MachineEntryEdgeTargets.ordered⟩
  have scratch : (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b =>
        let live := liveAtTerm entryCert b
        match b.term with
        | .brCmp _ _ r _ _ _ _ =>
          if isNonRegLoc entryCert.alloc r then
            live.all (fun v => getLoc entryCert.alloc v != .reg .r5) else true
        | _ => true) = true := by
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨MachineEntryEdgeDataLocal.source_scratch,
      MachineEntryEdgeDataLocal.ordered_scratch⟩
  apply List.all_eq_true.mpr
  intro b hb
  have hl := List.all_eq_true.mp hlocal b hb
  have hs := List.all_eq_true.mp scratch b hb
  have ht := List.all_eq_true.mp structural b hb
  have hlabel := List.all_eq_true.mp labels b hb
  have htargets : b.term.edges.all (checkTarget entryCert b) = true := by
    apply List.all_eq_true.mpr
    intro edge he
    have heStruct := List.all_eq_true.mp ht edge he
    have heLabel := List.all_eq_true.mp hlabel edge he
    unfold checkTarget
    cases hfind : findBlock? entryCert.func.blocks.toList edge.1 with
    | none => simp [hfind] at heStruct
    | some tb => simpa only [hfind, heStruct, heLabel, Bool.true_and] using
        (show (decide (TargetChecks entryCert b tb edge.2) &&
          (findLabelIdx (generateFuncCodeWithAlloc entryCert.func entryCert.alloc)
            (blockLabel entryCert.func edge.1)).isSome) = true from by
              simp only [hfind] at heStruct
              simp only [heStruct, heLabel, Bool.true_and])
  simp only [checkDataRefinement, Bool.and_eq_true, and_assoc] at hl ⊢
  exact ⟨hl.1, hl.2.1, htargets, hl.2.2, hs⟩

end VaultV1.Proofs.MachineEntryDataComposition
