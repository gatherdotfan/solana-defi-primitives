import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler
namespace VaultV1.Proofs.MachineLowerEntryBlocks
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem checked : (target.entry.blocks.toList.all fun blk =>
    listNoDup blk.params.toList &&
    blk.stmts.toList.all stmtImmWellFormed &&
    blk.term.edges.all fun (tgt, args) =>
      match findBlock? target.entry.blocks.toList tgt with
      | some tb => args.size == tb.params.size
      | none => false) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerEntryBlocks
