import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerNarrowMask
open LeanSVM.Compiler.LowerCertificate
open VaultV1.Proofs.ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
namespace VaultV1.Proofs.MachineLowerCursorNode10
private noncomputable def n10 : LowerNode := certificate.nodes[10]
private theorem rule : n10.rule = .inline := by decide +kernel
private theorem safe : decide (LowerStackAlloc.Cursor.SafeCode n10.srcCode) = true := by decide +kernel
private theorem lower : ScopedInlineLift.checkInlineLoopEntry context n10 = true := by decide +kernel
private theorem abi : InlineLift.checkInline context n10 = true := by decide +kernel
theorem checked : checkCursorNodeABICert (computeRegFacts target) (computeNarrowFacts target) context n10 = true := by
  simp [checkCursorNodeABICert, validateLowerNodeABICert, checkABICoreFactsCert,
    checkABICore, rule, safe, lower, abi]

end VaultV1.Proofs.MachineLowerCursorNode10
