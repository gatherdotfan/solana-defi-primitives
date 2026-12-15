import VaultV1.Proofs.MachineLowerCertificate
import VaultV1.Proofs.MachineLowerProgramRoles
import VaultV1.Proofs.MachineLowerStack
import VaultV1.Proofs.MachineLowerCalls
import VaultV1.Proofs.MachineLowerHelperCFG
import VaultV1.Proofs.MachineLowerReachability
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerProgramCFG
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : checkProgramCFG target = true := by
  simp only [checkProgramCFG, Bool.and_eq_true]
  repeat' constructor
  all_goals first
    | exact MachineLowerProgramRoles.entry
    | exact MachineLowerProgramRoles.helpers
    | exact MachineLowerProgramRoles.labels
    | exact MachineLowerProgramRoles.entry_label
    | exact MachineLowerCertificate.entry_cfg
    | exact MachineLowerStack.entry
    | exact MachineLowerCalls.entry
    | exact MachineLowerReachability.entry
    | exact MachineLowerReachability.helpers
    | decide_cbv
end VaultV1.Proofs.MachineLowerProgramCFG
