import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineLowerEntryShape
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem params : target.entry.params.size ≤ 1 := by decide_cbv
theorem stack : target.entry.stackAllocBytes ≤ 4096 := by decide_cbv
theorem entry_block : (match findBlock? target.entry.blocks.toList 0 with
    | some b0 => b0.params.isEmpty
    | none => false) = true := by decide_cbv
end VaultV1.Proofs.MachineLowerEntryShape
