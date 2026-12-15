import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler.LowerABIEndToEnd
namespace VaultV1.Proofs.MachineLowerRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : checkRootBindingABI ArtifactFrontier.source ArtifactFrontier.rodata
    ArtifactFrontier.target ArtifactFrontier.certificate = true := by decide_cbv
end VaultV1.Proofs.MachineLowerRoot
