import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineEntryLabelInventory
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem unique : listNoDup (entryCert.alloc.orderedBlocks.toList.map
    (fun b => blockLabel entryCert.func b.id)) = true := by decide_cbv
theorem all_targets :
    (entryCert.func.blocks.toList ++ entryCert.alloc.orderedBlocks.toList).all
      (fun b => b.term.edges.all fun e =>
        (entryCert.alloc.orderedBlocks.toList.map
          (fun ob => blockLabel entryCert.func ob.id)).contains
          (blockLabel entryCert.func e.1)) = true := by decide_cbv
end VaultV1.Proofs.MachineEntryLabelInventory
