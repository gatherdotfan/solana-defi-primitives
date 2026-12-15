import VaultV1.Proofs.MachineLowerCursorFirstFive
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorFirstTen
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

theorem next_five : ((certificate.nodes.toList.drop 5).take 5).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by decide +kernel

theorem checked : (certificate.nodes.toList.take 10).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  have split : certificate.nodes.toList.take 10 =
      certificate.nodes.toList.take 5 ++ (certificate.nodes.toList.drop 5).take 5 := by simpa using (List.take_add (i := 5) (j := 5) (l := certificate.nodes.toList))
  rw [split]
  simp only [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨MachineLowerCursorFirstFive.checked_abi, next_five⟩

end VaultV1.Proofs.MachineLowerCursorFirstTen
