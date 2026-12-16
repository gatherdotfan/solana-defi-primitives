import VaultV1.Proofs.MachineLowerCursorFirstNineteen
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorNode1272
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
private theorem syscall : OrdinaryLift.Effects.checkSyscall context certificate.nodes[1272] = true := by decide +kernel
private theorem safe : decide (LowerStackAlloc.Cursor.SafeCode certificate.nodes[1272].srcCode) = true := by decide +kernel
theorem checked : ((certificate.nodes.toList.drop 1272).take 1).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  have singleton : (certificate.nodes.toList.drop 1272).take 1 = [certificate.nodes[1272]] := by rfl
  rw [singleton]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  unfold checkCursorNodeABICert
  simp only [safe, syscall, Bool.true_and, Bool.true_or, Bool.or_true]
end VaultV1.Proofs.MachineLowerCursorNode1272
