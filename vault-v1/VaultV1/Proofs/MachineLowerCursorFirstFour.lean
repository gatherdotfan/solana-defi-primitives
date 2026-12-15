import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
namespace VaultV1.Proofs.MachineLowerCursorFirstFour
theorem checked : (certificate.nodes.toList.take 4).all
  (Cursor.checkNodeCert (computeRegFacts target) context) = true := by decide +kernel

theorem checked_abi : (certificate.nodes.toList.take 4).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by decide +kernel
end VaultV1.Proofs.MachineLowerCursorFirstFour
