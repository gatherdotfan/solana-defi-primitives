import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler.LowerABIEndToEnd
namespace VaultV1.Proofs.MachineLowerNoScratch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem checked : checkNoScratch ArtifactFrontier.context = true := by decide +kernel
end VaultV1.Proofs.MachineLowerNoScratch
