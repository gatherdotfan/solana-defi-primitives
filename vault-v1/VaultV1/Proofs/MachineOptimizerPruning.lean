import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineOptimizerPruning
open ArtifactFrontier ArtifactMachine
theorem entry_params : program.entry.params = (removeDeadHelpers { target with entry := program.entry, helpers := ArtifactOptimizer.certificate.optHelpers }).entry.params := by rfl
theorem entry_blocks : program.entry.blocks = (removeDeadHelpers { target with entry := program.entry, helpers := ArtifactOptimizer.certificate.optHelpers }).entry.blocks := by rfl
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem helper_count : (program.helpers.size == (removeDeadHelpers { target with entry := program.entry, helpers := ArtifactOptimizer.certificate.optHelpers }).helpers.size) = true := by decide +kernel
theorem helper_rows : ((List.zip program.helpers.toList (removeDeadHelpers { target with entry := program.entry, helpers := ArtifactOptimizer.certificate.optHelpers }).helpers.toList).all
    fun (h1, h2) => (h1.labelPrefix == h2.labelPrefix) &&
      decide (h1.params = h2.params) && decide (h1.blocks = h2.blocks) &&
      (h1.stackAllocBytes == h2.stackAllocBytes)) = true := by decide +kernel
end VaultV1.Proofs.MachineOptimizerPruning
