import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerHelperABI
namespace VaultV1.Proofs.MachineLowerLinks
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : checkNodeLinksABI ArtifactFrontier.context = true := by decide_cbv
end VaultV1.Proofs.MachineLowerLinks
