import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerCalls
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem entry : (target.entry.blocks.toList.all fun blk =>
    blk.stmts.toList.all fun s =>
      match s with
      | .call _ lbl _ => (target.helpers.toList.map (·.labelPrefix)).contains lbl
      | _ => true) = true := by decide_cbv
theorem helpers : (target.helpers.toList.all fun h =>
    h.blocks.toList.all fun blk =>
      blk.stmts.toList.all fun s =>
        match s with
        | .call _ lbl _ => (target.helpers.toList.map (·.labelPrefix)).contains lbl
        | _ => true) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerCalls
