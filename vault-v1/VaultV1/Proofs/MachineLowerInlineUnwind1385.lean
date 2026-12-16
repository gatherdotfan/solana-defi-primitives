import VaultV1.Proofs.MachineLowerCursorFirstNineteen
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerCertificate
open VaultV1.Proofs.ArtifactFrontier
namespace VaultV1.Proofs.MachineLowerInlineUnwind1385
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private theorem hsucc : 1449 ∈ certificate.nodes[1385].succs := by
  change 1449 ∈ List.range 1450
  exact List.mem_range.mpr (by decide)
private theorem htarget : (context.cert.nodes[1449]?.toList.any fun t =>
  decide (t.srcCode = .ret 14 ∧ t.kont = certificate.nodes[1385].kont ∧
    t.irLoc = certificate.nodes[1385].irLoc ∧
    t.callDepth? = certificate.nodes[1385].callDepth? ∧ t.jpMap = [] ∧
    ∀ p ∈ t.varMap, p.1 = 14 ∧ (7, p.2) ∈ certificate.nodes[1385].varMap)) = true := by decide +kernel
private theorem hcode : certificate.nodes[1385].srcCode = .ret 7 := by rfl
theorem unwind : LowerInline.checkUnwind context certificate.nodes[1385] [14] = true := by
  simp only [LowerInline.checkUnwind, hcode, List.all_cons, List.all_nil, Bool.and_true]
  exact List.any_eq_true.mpr ⟨1449, hsucc, htarget⟩
private theorem hbase : InlineLift.checkBase context { certificate.nodes[1385] with kont := .direct none } = true := by decide +kernel
private theorem hmode : certificate.nodes[1385].kont = .loop none [14] := by rfl
private theorem hrule : certificate.nodes[1385].rule = .inline := by rfl
theorem inlineRet : InlineLift.checkInlineRet context certificate.nodes[1385] = true := by
  change (certificate.nodes[1385].rule == .inline &&
    (LowerInline.checkUnwind context certificate.nodes[1385] [14] &&
      InlineLift.checkBase context { certificate.nodes[1385] with kont := .direct none })) = true
  rw [unwind, hbase]
  simp [hrule]
end VaultV1.Proofs.MachineLowerInlineUnwind1385
