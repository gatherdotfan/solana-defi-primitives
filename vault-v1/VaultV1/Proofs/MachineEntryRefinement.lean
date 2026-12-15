import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineEntryRefinement
open ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : validateFuncRefinementFull program.helpers.toList program.entry
    entryCert.alloc entryCert.inCert entryCert.outCert = true := by decide_cbv
end VaultV1.Proofs.MachineEntryRefinement
