import VaultV1.Proofs.MachineLowerCursorFirstFour
import VaultV1.Proofs.MachineLowerCursorNode5
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace VaultV1.Proofs.MachineLowerCursorFirstFive
private theorem split : certificate.nodes.toList.take 5 =
    certificate.nodes.toList.take 4 ++ [certificate.nodes[4]] := by rfl
theorem checked : (certificate.nodes.toList.take 5).all
  (Cursor.checkNodeCert (computeRegFacts target) context) = true := by
  rw [split]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  have h5 := VaultV1.Proofs.MachineLowerCursorNode5.checked
  change Cursor.checkNodeCert (computeRegFacts target) context certificate.nodes[4] = true at h5
  exact Bool.and_eq_true_iff.mpr ⟨VaultV1.Proofs.MachineLowerCursorFirstFour.checked, h5⟩

theorem checked_abi : (certificate.nodes.toList.take 5).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  rw [split]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  have h5 := VaultV1.Proofs.MachineLowerCursorNode5.checked_abi
  change checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target)
    context certificate.nodes[4] = true at h5
  exact Bool.and_eq_true_iff.mpr ⟨VaultV1.Proofs.MachineLowerCursorFirstFour.checked_abi, h5⟩

end VaultV1.Proofs.MachineLowerCursorFirstFive
