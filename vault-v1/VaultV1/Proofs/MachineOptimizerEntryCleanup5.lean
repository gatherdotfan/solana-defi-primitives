import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerEntryCleanup5
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : validateOptStepWithCert VaultV1.Proofs.ArtifactOptimizer.certificate.entryTrace[5]!.1 VaultV1.Proofs.ArtifactOptimizer.certificate.entryTrace[5]!.2 = true := by decide_cbv
end VaultV1.Proofs.MachineOptimizerEntryCleanup5
