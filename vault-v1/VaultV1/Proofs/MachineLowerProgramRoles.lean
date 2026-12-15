import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerProgramRoles
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem entry : target.entry.isEntry = true := by decide_cbv
theorem helpers : target.helpers.toList.all (!·.isEntry) = true := by decide_cbv
theorem labels : listNoDup (target.helpers.toList.map (·.labelPrefix)) = true := by decide_cbv
theorem entry_label : (!(target.helpers.toList.map (·.labelPrefix)).contains target.entry.labelPrefix) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerProgramRoles
