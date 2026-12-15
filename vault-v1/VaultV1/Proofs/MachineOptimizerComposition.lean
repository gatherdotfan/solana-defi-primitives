import VaultV1.Proofs.MachineOptimizerEntryComposition
import VaultV1.Proofs.MachineOptimizerHelperTraces
import VaultV1.Proofs.MachineOptimizerShape
import VaultV1.Proofs.MachineOptimizerPruning
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerComposition
open ArtifactFrontier ArtifactMachine ArtifactOptimizer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem checked (entry : validateFuncOptTrace target.entry program.entry certificate.entryTrace = true) :
    validateOptProgram target program certificate = true := by
  unfold validateOptProgram
  simp only [Bool.and_eq_true, and_assoc]
  exact ⟨MachineOptimizerShape.helper_count, MachineOptimizerShape.trace_count,
    entry, MachineOptimizerHelperTraces.checked,
    by simpa using MachineOptimizerPruning.entry_params,
    by simpa using MachineOptimizerPruning.entry_blocks,
    MachineOptimizerPruning.helper_count, MachineOptimizerPruning.helper_rows,
    MachineOptimizerShape.rodata, MachineOptimizerShape.entry_stack⟩

theorem checked_from_forward0
    (step0 : validateOptStepWithCert certificate.entryTrace[0]!.1
      certificate.entryTrace[0]!.2 = true) :
    validateOptProgram target program certificate = true :=
  checked (MachineOptimizerEntryComposition.checked step0)

end VaultV1.Proofs.MachineOptimizerComposition
