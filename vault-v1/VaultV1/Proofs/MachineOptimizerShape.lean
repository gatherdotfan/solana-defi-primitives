import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineOptimizerShape
open ArtifactFrontier ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem helper_count : (target.helpers.size == ArtifactOptimizer.certificate.optHelpers.size) = true := by decide +kernel
theorem trace_count : (ArtifactOptimizer.certificate.helperTraces.length == target.helpers.size) = true := by decide +kernel
theorem rodata : (target.rodata.data == program.rodata.data) = true := by decide +kernel
theorem entry_stack : (target.entry.stackAllocBytes == program.entry.stackAllocBytes) = true := by decide +kernel
end VaultV1.Proofs.MachineOptimizerShape
