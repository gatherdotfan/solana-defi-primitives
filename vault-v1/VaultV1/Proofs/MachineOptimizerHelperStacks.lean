import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineOptimizerHelperStacks
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem checked : ((List.zip
    (target.helpers.toList.zip ArtifactOptimizer.certificate.optHelpers.toList)
    ArtifactOptimizer.certificate.helperTraces).all
    (fun ((hRaw, hOpt), _) => hRaw.stackAllocBytes == hOpt.stackAllocBytes)) = true := by
  decide +kernel
end VaultV1.Proofs.MachineOptimizerHelperStacks
