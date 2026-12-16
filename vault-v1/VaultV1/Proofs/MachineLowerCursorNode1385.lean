import VaultV1.Proofs.MachineLowerInlineUnwind1385
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerCursorNode1385
set_option maxRecDepth 8192
private theorem rule : certificate.nodes[1385].rule = .inline := by rfl
private theorem safe : decide (LowerStackAlloc.Cursor.SafeCode certificate.nodes[1385].srcCode) = true := by decide +kernel
private theorem valid : validateLowerNodeABICert (computeRegFacts target) (computeNarrowFacts target) context certificate.nodes[1385] = true := by
  unfold validateLowerNodeABICert
  simp only [rule, MachineLowerInlineUnwind1385.inlineRet, Bool.or_true, Bool.true_or]
private theorem core : checkABICoreFactsCert (computeRegFacts target) (computeNarrowFacts target) context certificate.nodes[1385] = true := by
  unfold checkABICoreFactsCert checkABICore
  simp only [rule, MachineLowerInlineUnwind1385.inlineRet, Bool.or_true, Bool.true_or]
theorem checked : ((certificate.nodes.toList.drop 1385).take 1).all
  (checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context) = true := by
  have singleton : (certificate.nodes.toList.drop 1385).take 1 = [certificate.nodes[1385]] := by rfl
  rw [singleton]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  unfold checkCursorNodeABICert
  simp only [safe, valid, core, Bool.true_and, Bool.true_or, Bool.or_true]
end VaultV1.Proofs.MachineLowerCursorNode1385
