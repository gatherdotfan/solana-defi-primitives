import VaultV1.Proofs.MachineLowerStatic
import VaultV1.Proofs.MachineLowerRoot
import VaultV1.Proofs.MachineLowerLinks
import VaultV1.Proofs.MachineLowerProgramCFG
import VaultV1.Proofs.MachineLowerCertified
import VaultV1.Proofs.MachineLowerNoScratch
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
namespace VaultV1.Proofs.MachineLowerABIComposition
open ArtifactFrontier
theorem checked (nodes : (certificate.nodes.toList.all fun n =>
    validateLowerNodeABICert (computeRegFacts target) (computeNarrowFacts target) context n &&
    checkABICoreFactsCert (computeRegFacts target) (computeNarrowFacts target) context n) = true) :
    validateLowerProgramABI source rodata target certificate .allocationCursor = true := by
  unfold validateLowerProgramABI
  apply Bool.or_eq_true_iff.mpr
  right
  unfold validateLowerProgramABICert
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  exact ⟨LowerRegFacts.compute_checked target,
    Or.inr (LowerNarrowMask.computeNarrow_checked target),
    Or.inr ⟨MachineLowerNoScratch.checked,
      Or.inr ⟨MachineLowerStatic.mono, MachineLowerProgramCFG.checked,
        MachineLowerCertified.checked, MachineLowerStatic.rodata,
        MachineLowerStatic.kinds, MachineLowerRoot.checked,
        MachineLowerLinks.checked, nodes⟩⟩⟩
end VaultV1.Proofs.MachineLowerABIComposition
