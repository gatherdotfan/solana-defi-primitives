import VaultV1.Proofs.MachineOptimizerHelperStacks
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineOptimizerHelperTraces
open VaultV1.Proofs.ArtifactFrontier VaultV1.Proofs.ArtifactOptimizer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem helper_traces : ((List.zip (target.helpers.toList.zip certificate.optHelpers.toList) certificate.helperTraces).all (fun ((hRaw, hOpt), tr) => LeanSVM.Compiler.OptimizeProofs.validateFuncOptTrace hRaw hOpt tr)) = true := by decide +kernel

theorem checked : ((List.zip (target.helpers.toList.zip certificate.optHelpers.toList) certificate.helperTraces).all
    (fun ((hRaw, hOpt), tr) => (hRaw.stackAllocBytes == hOpt.stackAllocBytes) &&
      LeanSVM.Compiler.OptimizeProofs.validateFuncOptTrace hRaw hOpt tr)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hs := List.all_eq_true.mp VaultV1.Proofs.MachineOptimizerHelperStacks.checked x hx
  have ht := List.all_eq_true.mp helper_traces x hx
  cases x with
  | mk pair tr =>
    cases pair with
    | mk hRaw hOpt =>
      simp only [Bool.and_eq_true]
      exact ⟨hs, ht⟩
end VaultV1.Proofs.MachineOptimizerHelperTraces
