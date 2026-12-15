import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineLowerEntryABI
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : (target.entry.blocks.toList.all fun blk =>
    blk.term.edges.all (fun (tgt, _) => tgt != 0) &&
    blk.stmts.toList.all fun s =>
      match s with
      | .syscall _ _ args => args.size ≤ 5
      | .call _ lbl args =>
        args.size ≤ 5 &&
        match findHelper? target.helpers.toList lbl with
        | some hf => args.size == hf.params.size
        | none => false
      | _ => true) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerEntryABI
