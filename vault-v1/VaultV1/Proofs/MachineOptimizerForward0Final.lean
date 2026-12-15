import VaultV1.Proofs.MachineOptimizerForward0All
import VaultV1.Proofs.MachineOptimizerEntryForward0Outer
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerForward0Final
open ArtifactOptimizer MachineOptimizerForward0Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem checked : validateOptStepWithCert certificate.entryTrace[0]!.1 certificate.entryTrace[0]!.2 = true := by
  change (let s := certificate.entryTrace[0]!.1
    let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
    let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
    checkForwardOptStep s.before s.after fm reach) = true
  dsimp only
  rw [checker_eq]
  simp only [Bool.and_eq_true, and_assoc]
  exact ⟨MachineOptimizerEntryForward0Outer.params,
    MachineOptimizerEntryForward0Outer.raw_cfg,
    MachineOptimizerEntryForward0Outer.optimized_cfg,
    MachineOptimizerEntryForward0Outer.block_count,
    MachineOptimizerEntryForward0Outer.reach_start,
    MachineOptimizerEntryForward0Outer.empty_initial_facts,
    MachineOptimizerForward0All.rows_checked⟩
end VaultV1.Proofs.MachineOptimizerForward0Final
