import VaultV1.Proofs.MachineOptimizerForward0Rows
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerForward0Chunk0
open ArtifactOptimizer MachineOptimizerForward0Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   ((List.zip s.before.blocks.toList s.after.blocks.toList).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
end VaultV1.Proofs.MachineOptimizerForward0Chunk0
