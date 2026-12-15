import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineEntryIdentity
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked :
    program.entry.isEntry &&
    program.helpers.toList.all (!·.isEntry) &&
    checkProgramCFG program &&
    (entryCert.func.name == program.entry.name &&
     entryCert.func.params == program.entry.params &&
     blocksLookupEquiv entryCert.func.blocks.toList program.entry.blocks.toList &&
     entryCert.func.stackAllocBytes == program.entry.stackAllocBytes) = true := by
  decide_cbv
end VaultV1.Proofs.MachineEntryIdentity
