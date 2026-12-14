import VaultV1.Proofs.SourceSquadsConfigurationThreshold
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationTag
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU8 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU8 = some .b1 := by decide +kernel

theorem accepts (s : SvmState) (sp data : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h390 : env.vars 390 = some (.scalar data))
    (h419 : env.vars 419 = some .erased)
    (h26 : env.vars 26 = some (.scalar 1))
    (tag : s.readU8 (data + 94) <= 1) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_827 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_821 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 425 = some (.scalar (s.readU8 (data + 94)).toUInt64) ∧
      next.vars 426 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 422 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h425, ?h426, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h390] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 94) .b1))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h419,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h26,evalPrim,
        ← svmState_readU8_eq_loadBytes] <;> rfl)) ?_
    refine .step (.casesTake (by
      have htag : (s.readU8 (data + 94)).toUInt64 ≤ 1 := by
        apply UInt64.le_iff_toNat_le.mpr
        simpa using UInt8.le_iff_toNat_le.mp tag
      simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,htag,boolW] <;> rfl)) ?_
    exact .refl _
  case h425 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      ← svmState_readU8_eq_loadBytes]
  case h426 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 422 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 422 (by decide),neq 423 (by decide),neq 424 (by decide),
      neq 425 (by decide),neq 426 (by decide),neq 427 (by decide),↓reduceIte]

theorem rejects (s : SvmState) (sp data : Ptr) (env : MonoEnv)
    (h390 : env.vars 390 = some (.scalar data))
    (h419 : env.vars 419 = some .erased)
    (h26 : env.vars 26 = some (.scalar 1))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (tag : ¬ s.readU8 (data + 94) <= 1) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_827 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h390] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 94) .b1))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h419,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h26,evalPrim,
      ← svmState_readU8_eq_loadBytes] <;> rfl)) ?_
  refine .step (.casesTake (by
    have hbad : ¬ (s.readU8 (data + 94)).toUInt64 ≤ 1 := by
      intro h
      apply tag
      apply UInt8.le_iff_toNat_le.mpr
      simpa using UInt64.le_iff_toNat_le.mp h
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,hbad,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationTag
