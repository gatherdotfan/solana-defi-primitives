import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerNarrowMask
open VaultV1.Proofs.ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
namespace VaultV1.Proofs.MachineLowerCursorNode5
private noncomputable def n5 : LowerNode := certificate.nodes[4]
private theorem n5_loc : n5.irLoc = ⟨none, 0, 1⟩ := by decide +kernel
private theorem root_empty : entryFacts (computeRegFacts target) target.entry 0 = [] := by
  have h := compute_checked target
  simp only [checkRegFacts, Bool.and_eq_true] at h
  exact List.isEmpty_iff.mp h.1.1
private theorem at_loc_same (p : Program) (rf : RegFactsCert)
    (empty : entryFacts rf p.entry 0 = []) :
    atLoc p rf ⟨none, 0, 1⟩ = atLoc p [] ⟨none, 0, 1⟩ := by
  change (match findBlock? p.entry.blocks.toList 0 with
    | none => []
    | some b => transferBlock (entryFacts rf p.entry 0) (b.stmts.toList.take 1)) =
    (match findBlock? p.entry.blocks.toList 0 with
    | none => []
    | some b => transferBlock (entryFacts [] p.entry 0) (b.stmts.toList.take 1))
  rw [empty]
  rfl
private theorem facts_same : atLoc target (computeRegFacts target) n5.irLoc = atLoc target [] n5.irLoc := by
  rw [n5_loc]
  exact at_loc_same target (computeRegFacts target) root_empty
private theorem node5_alloc_empty : Cursor.checkAllocCert [] context n5 = true := by decide +kernel
private theorem node5_alloc_computed : Cursor.checkAllocCert (computeRegFacts target) context n5 = true := by
  have he := node5_alloc_empty
  unfold Cursor.checkAllocCert at he ⊢
  simpa only [show context.target = target by rfl, facts_same] using he
theorem checked : Cursor.checkNodeCert (computeRegFacts target) context n5 = true := by
  simp [Cursor.checkNodeCert, Cursor.checkNodeOrdinaryCert, node5_alloc_computed]

private theorem pending : pendingNotAt context n5.kont.site n5.irLoc = true := by decide +kernel

/-- The actual allocation node passes the release-relevant cursor ABI checker. -/
theorem checked_abi : checkCursorNodeABICert (computeRegFacts target)
    (computeNarrowFacts target) context n5 = true := by
  unfold checkCursorNodeABICert checkAllocABICert
  simp [node5_alloc_computed, pending]

end VaultV1.Proofs.MachineLowerCursorNode5
