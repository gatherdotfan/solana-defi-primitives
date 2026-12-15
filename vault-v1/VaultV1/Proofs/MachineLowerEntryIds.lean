import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerEntryIds
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : listNoDup (target.entry.blocks.toList.map (·.id)) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerEntryIds
