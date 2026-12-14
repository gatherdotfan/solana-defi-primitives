import VaultV1.Proofs.SourceSquadsConfigurationHeaderExecutable
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationHeaderLength
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by decide +kernel

theorem accepts_length (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h175 : env.vars 175 = some (.scalar 80))
    (h382 : env.vars 382 = some .erased)
    (length : s.readU64 (multisig + 80) >= 100) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_865 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_859 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 386 = some (.scalar (s.readU64 (multisig + 80))) ∧
      next.vars 387 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 384 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h386, ?h387, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h175] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 80) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h382,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, length, boolW]
  case h386 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h387 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 384 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 384 (by decide), neq 385 (by decide), neq 386 (by decide),
      neq 387 (by decide), neq 388 (by decide), neq 389 (by decide), ↓reduceIte]

theorem rejects_length (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h175 : env.vars 175 = some (.scalar 80))
    (h382 : env.vars 382 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (length : ¬ s.readU64 (multisig + 80) >= 100) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_865 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h175] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 80) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h382,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, length, boolW]
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationHeaderLength
