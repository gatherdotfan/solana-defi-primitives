import VaultV1.Proofs.MachineLowerCursorFirstNineteen
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorNode557
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

theorem checked : ((certificate.nodes.toList.drop 557).take 1).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by decide +kernel

end VaultV1.Proofs.MachineLowerCursorNode557
