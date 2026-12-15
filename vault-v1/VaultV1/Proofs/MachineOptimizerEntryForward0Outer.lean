import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerEntryForward0Outer
open ArtifactOptimizer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

theorem kind : certificate.entryTrace[0]!.1.kind = .forwardOpt := by rfl
theorem params : (certificate.entryTrace[0]!.1.before.params ==
    certificate.entryTrace[0]!.1.after.params) = true := by decide +kernel
theorem block_count : (certificate.entryTrace[0]!.1.before.blocks.size ==
    certificate.entryTrace[0]!.1.after.blocks.size) = true := by decide +kernel
theorem raw_cfg : checkBlocksCFG certificate.entryTrace[0]!.1.before.params
    certificate.entryTrace[0]!.1.before.blocks.toList = true := by decide_cbv
theorem optimized_cfg : checkBlocksCFG certificate.entryTrace[0]!.1.after.params
    certificate.entryTrace[0]!.1.after.blocks.toList = true := by decide_cbv
theorem reach_start : (match certificate.entryTrace[0]!.2 with
    | .forwardOpt _ reach => reach.contains 0
    | _ => false) = true := by decide +kernel
theorem empty_initial_facts : (match certificate.entryTrace[0]!.2 with
    | .forwardOpt facts _ => (lookupSymFacts facts 0).isEmpty
    | _ => false) = true := by decide +kernel
end VaultV1.Proofs.MachineOptimizerEntryForward0Outer
