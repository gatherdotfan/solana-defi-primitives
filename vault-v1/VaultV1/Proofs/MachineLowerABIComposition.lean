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
/-- The allocation-cursor policy must use its dedicated ABI validator. The
ordinary exact-host node conjunction rejects the real allocation node. -/
theorem checked (nodes : validateCursorProgramABICert
    (computeRegFacts target) (computeNarrowFacts target)
    source rodata target certificate = true) :
    validateLowerProgramABI source rodata target certificate .allocationCursor = true := by
  unfold validateLowerProgramABI
  apply Bool.or_eq_true_iff.mpr
  right
  unfold validateLowerProgramABICert
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  exact ⟨LowerRegFacts.compute_checked target,
    Or.inr (LowerNarrowMask.computeNarrow_checked target),
    Or.inl (Or.inr nodes)⟩

end VaultV1.Proofs.MachineLowerABIComposition
