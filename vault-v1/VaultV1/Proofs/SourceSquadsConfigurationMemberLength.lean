import VaultV1.Proofs.SourceSquadsConfigurationTagJoin
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMemberLength

theorem accepts (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (bump length : UInt64)
    (h301 : env.vars 301 = some (.scalar bump))
    (h224 : env.vars 224 = some (.scalar 99))
    (h297 : env.vars 297 = some (.scalar length))
    (enough : length >= bump + 5 + 99) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_769 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 302 = some (.scalar 5) ∧
      next.vars 303 = some (.scalar (bump + 5)) ∧
      next.vars 304 = some (.scalar (bump + 5 + 99)) ∧
      (∀ v, v < 302 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h302, ?h303, ?h304, ?frame⟩
  case trace =>
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h301,h224,h297]
          <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,enough,boolW]
  case h302 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case h303 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case h304 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 302 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 302 (by decide),neq 303 (by decide),neq 304 (by decide),
      neq 305 (by decide),↓reduceIte]

theorem rejects (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (bump length : UInt64)
    (h301 : env.vars 301 = some (.scalar bump))
    (h224 : env.vars 224 = some (.scalar 99))
    (h297 : env.vars 297 = some (.scalar length))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h295 : env.vars 295 = some .erased)
    (short : ¬ length >= bump + 5 + 99) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,
          h301,h224,h297,h72,h295] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,short,boolW]
end VaultV1.Proofs.SourceSquadsConfigurationMemberLength
