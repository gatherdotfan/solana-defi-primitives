import VaultV1.Proofs.MachineOptimizerComposition
import VaultV1.Proofs.MachineOptimizerForward0Final
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerCertified
open ArtifactFrontier ArtifactMachine ArtifactOptimizer
/-- The strict compiler's actual optimizer certificate validates for this Vault program. -/
theorem checked : validateOptProgram target program certificate = true :=
  MachineOptimizerComposition.checked_from_forward0 MachineOptimizerForward0Final.checked
end VaultV1.Proofs.MachineOptimizerCertified
