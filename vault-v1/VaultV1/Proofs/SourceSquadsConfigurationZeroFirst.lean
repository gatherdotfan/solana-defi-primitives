import VaultV1.Proofs.SourceSquadsConfigurationDiscriminator
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationZero
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by decide +kernel

theorem accepts_first (s : SvmState) (sp data : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h390 : env.vars 390 = some (.scalar data))
    (h284 : env.vars 284 = some (.scalar 40))
    (h393 : env.vars 393 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (zero : s.readU64 (data + 40) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_853 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_848 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 396 = some (.scalar (data + 40)) ∧
      next.vars 399 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 396 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h396, ?h399, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h390,h284] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 40) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h393,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
        evalPrim,SourceHelpers.word_mask,zero,
        ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,zero,boolW,beq_iff_eq,↓reduceIte]
  case h396 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      SourceHelpers.word_mask]
  case h399 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 396 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 396 (by decide),neq 397 (by decide),neq 398 (by decide),
      neq 399 (by decide),neq 400 (by decide),↓reduceIte]

theorem rejects_first (s : SvmState) (sp data : Ptr) (env : MonoEnv)
    (h390 : env.vars 390 = some (.scalar data))
    (h284 : env.vars 284 = some (.scalar 40))
    (h393 : env.vars 393 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (nonzero : s.readU64 (data + 40) ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_853 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h390,h284] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 40) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h393,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
      evalPrim,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
  refine .step (.casesTake (by
    have nz : (s.readU64 (data + 40) == 0) = false :=
      beq_eq_false_iff_ne.mpr nonzero
    simp only [casesTarget,SourceReserve.lookup_bind,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes,nz,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationZero
