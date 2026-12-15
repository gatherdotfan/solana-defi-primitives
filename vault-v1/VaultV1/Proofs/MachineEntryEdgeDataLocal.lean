import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineEntryEdgeDataLocal
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem source : (entryCert.func.blocks.toList.all fun b =>
    let live := liveAtTerm entryCert b
    live.all (vregLocValid (alignedBaseStack entryCert.func.stackAllocBytes)
      entryCert.alloc.totalStackBytes entryCert.alloc) &&
    b.term.usedRegs.toList.all (fun v => live.contains v) &&
    (operandCode entryCert.alloc b.term).all moveInsn) = true := by decide_cbv
theorem ordered : (entryCert.alloc.orderedBlocks.toList.all fun b =>
    let live := liveAtTerm entryCert b
    live.all (vregLocValid (alignedBaseStack entryCert.func.stackAllocBytes)
      entryCert.alloc.totalStackBytes entryCert.alloc) &&
    b.term.usedRegs.toList.all (fun v => live.contains v) &&
    (operandCode entryCert.alloc b.term).all moveInsn) = true := by decide_cbv
theorem source_scratch : (entryCert.func.blocks.toList.all fun b =>
    let live := liveAtTerm entryCert b
    match b.term with
    | .brCmp _ _ r _ _ _ _ =>
      if isNonRegLoc entryCert.alloc r then
        live.all (fun v => getLoc entryCert.alloc v != .reg .r5) else true
    | _ => true) = true := by decide_cbv
theorem ordered_scratch : (entryCert.alloc.orderedBlocks.toList.all fun b =>
    let live := liveAtTerm entryCert b
    match b.term with
    | .brCmp _ _ r _ _ _ _ =>
      if isNonRegLoc entryCert.alloc r then
        live.all (fun v => getLoc entryCert.alloc v != .reg .r5) else true
    | _ => true) = true := by decide_cbv
end VaultV1.Proofs.MachineEntryEdgeDataLocal
