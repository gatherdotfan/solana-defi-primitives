import VaultV1.Proofs.MachineLowerCursorFirstTen
import VaultV1.Proofs.MachineLowerCursorNode10
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorFirstEleven
set_option maxRecDepth 8192
private theorem singleton : (certificate.nodes.toList.drop 10).take 1 = [certificate.nodes[10]] := by rfl
private theorem eleventh : ((certificate.nodes.toList.drop 10).take 1).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  rw [singleton]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have h := VaultV1.Proofs.MachineLowerCursorNode10.checked
  change checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context certificate.nodes[10] = true at h
  exact h
theorem checked : (certificate.nodes.toList.take 11).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  have split : certificate.nodes.toList.take 11 = certificate.nodes.toList.take 10 ++ (certificate.nodes.toList.drop 10).take 1 := by
    simpa using (List.take_add (i := 10) (j := 1) (l := certificate.nodes.toList))
  rw [split]
  simp only [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨VaultV1.Proofs.MachineLowerCursorFirstTen.checked, eleventh⟩

end VaultV1.Proofs.MachineLowerCursorFirstEleven
