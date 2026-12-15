import VaultV1.Proofs.MachineLowerCertificate
import VaultV1.Proofs.MachineLowerProgramCFG
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineLowerCertified
open ArtifactFrontier
theorem checked : certifyLoweredProg target = true := by
  simp only [certifyLoweredProg, Bool.and_eq_true]
  exact ⟨⟨MachineLowerProgramCFG.checked, MachineLowerCertificate.entry⟩,
    MachineLowerStructure.helpers⟩
end VaultV1.Proofs.MachineLowerCertified
