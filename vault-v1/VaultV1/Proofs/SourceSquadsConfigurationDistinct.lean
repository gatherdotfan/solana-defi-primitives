import VaultV1.Proofs.SourceSquadsConfigurationCount
import VaultV1.Proofs.SourcePubkeyEq
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationDistinct

theorem accepts_ab (s : SvmState) (sp a b : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h132 : env.vars 132 = some (.scalar a))
    (h133 : env.vars 133 = some (.scalar b))
    (h310 : env.vars 310 = some .erased)
    (different : readPubkey s a ≠ readPubkey s b) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_762 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_756 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 315 = some .erased ∧
      (∀ v, v < 313 → next.vars v = env.vars v) := by
  have rep := SourcePubkeyEq.result_of_ne s a b different
  refine ⟨?next, ?trace, ?h315, ?frame⟩
  case trace =>
    refine .step (.letCall (by
      simp only [evalRhs,evalAtoms,evalAtom,h132,h133,h310] <;> rfl)) ?_
    refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) rep _ _)) ?_
    exact .refl _
  case h315 => simp only [SourceReserve.lookup_bind,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 313 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 313 (by decide),neq 314 (by decide),neq 315 (by decide),↓reduceIte]

theorem rejects_ab (s : SvmState) (sp a b : Ptr) (env : MonoEnv)
    (h132 : env.vars 132 = some (.scalar a))
    (h133 : env.vars 133 = some (.scalar b))
    (h310 : env.vars 310 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (equal : readPubkey s a = readPubkey s b) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_762 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have result := SourcePubkeyEq.result_of_equal s a b equal
  refine .step (.letCall (by
    simp only [evalRhs,evalAtoms,evalAtom,h132,h133,h310] <;> rfl)) ?_
  refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := true) (by rfl)
    (Or.inl result) _ _)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationDistinct
