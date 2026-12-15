import VaultV1.Proofs.MachineLowerCursorFirstEleven
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorFirstNineteen
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

theorem next_eight : ((certificate.nodes.toList.drop 11).take 8).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by decide +kernel

theorem checked : (certificate.nodes.toList.take 19).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  have split : certificate.nodes.toList.take 19 = certificate.nodes.toList.take 11 ++ (certificate.nodes.toList.drop 11).take 8 := by
    simpa using (List.take_add (i := 11) (j := 8) (l := certificate.nodes.toList))
  rw [split]
  simp only [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨MachineLowerCursorFirstEleven.checked, next_eight⟩

end VaultV1.Proofs.MachineLowerCursorFirstNineteen
