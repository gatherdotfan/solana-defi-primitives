import VaultV1.Proofs.MachineLowerEntryShape
import VaultV1.Proofs.MachineLowerEntryIds
import VaultV1.Proofs.MachineLowerEntrySSA
import VaultV1.Proofs.MachineLowerEntryBlocks
import VaultV1.Proofs.MachineLowerEntryABI
import VaultV1.Proofs.MachineLowerStructure
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineLowerCertificate
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem entry_cfg : checkBlocksCFG target.entry.params target.entry.blocks.toList = true := by
  simp only [checkBlocksCFG, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨Nat.le_trans MachineLowerEntryShape.params (by omega),
    MachineLowerEntryIds.checked⟩, MachineLowerEntrySSA.checked⟩,
    by decide_cbv⟩, MachineLowerEntryBlocks.checked⟩
theorem entry : checkLoweredFunc target.helpers.toList true target.entry = true := by
  simp only [checkLoweredFunc, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨by simpa using MachineLowerEntryShape.params,
    MachineLowerEntryShape.stack⟩, entry_cfg⟩,
    MachineLowerEntryShape.entry_block⟩, MachineLowerEntryABI.checked⟩
end VaultV1.Proofs.MachineLowerCertificate
