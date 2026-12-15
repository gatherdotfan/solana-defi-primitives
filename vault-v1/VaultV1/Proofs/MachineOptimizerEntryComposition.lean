import VaultV1.Proofs.MachineOptimizerEntryForward3
import VaultV1.Proofs.MachineOptimizerEntryDce1
import VaultV1.Proofs.MachineOptimizerEntryDce4
import VaultV1.Proofs.MachineOptimizerEntryCleanup2
import VaultV1.Proofs.MachineOptimizerEntryCleanup5
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerEntryComposition
open ArtifactFrontier ArtifactMachine ArtifactOptimizer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem trace_list : certificate.entryTrace = [certificate.entryTrace[0]!, certificate.entryTrace[1]!, certificate.entryTrace[2]!, certificate.entryTrace[3]!, certificate.entryTrace[4]!, certificate.entryTrace[5]!] := by rfl

theorem checked (step0 : validateOptStepWithCert certificate.entryTrace[0]!.1 certificate.entryTrace[0]!.2 = true) :
  validateFuncOptTrace target.entry program.entry certificate.entryTrace = true := by
  rw [trace_list]
  simp only [validateFuncOptTrace, step0,
    MachineOptimizerEntryDce1.checked,
    MachineOptimizerEntryCleanup2.checked,
    MachineOptimizerEntryForward3.checked,
    MachineOptimizerEntryDce4.checked,
    MachineOptimizerEntryCleanup5.checked]
  rfl
end VaultV1.Proofs.MachineOptimizerEntryComposition
