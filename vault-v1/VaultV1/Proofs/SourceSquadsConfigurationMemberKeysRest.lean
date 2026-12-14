import VaultV1.Proofs.SourceSquadsConfigurationMemberKeys
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMemberKeysRest

theorem accepts_b (s : SvmState) (sp a b : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h324 : env.vars 324 = some (.scalar a))
    (h133 : env.vars 133 = some (.scalar b))
    (h329 : env.vars 329 = some .erased)
    (equal : readPubkey s a = readPubkey s b) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_735 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_731 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 332 = some .erased ∧
      (∀ v, v < 330 → next.vars v = env.vars v) := by
  have result := SourcePubkeyEq.result_of_equal s a b equal
  refine ⟨?next, ?trace, ?h332, ?frame⟩
  case trace =>
    refine .step (.letCall (by
      simp only [evalRhs,evalAtoms,evalAtom,h324,h133,h329]
        <;> rfl)) ?_
    refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := true) (by rfl)
      (Or.inl result) _ _)) ?_
    exact .refl _
  case h332 => simp only [SourceReserve.lookup_bind,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 330 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 330 (by decide),neq 331 (by decide),neq 332 (by decide),↓reduceIte]

theorem rejects_b (s : SvmState) (sp a b : Ptr) (env : MonoEnv)
    (h324 : env.vars 324 = some (.scalar a))
    (h133 : env.vars 133 = some (.scalar b))
    (h329 : env.vars 329 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (different : readPubkey s a ≠ readPubkey s b) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_735 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have rep := SourcePubkeyEq.result_of_ne s a b different
  refine .step (.letCall (by
    simp only [evalRhs,evalAtoms,evalAtom,h324,h133,h329]
      <;> rfl)) ?_
  refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := false) (by rfl)
    rep _ _)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem accepts_c (s : SvmState) (sp a b : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h326 : env.vars 326 = some (.scalar a))
    (h137 : env.vars 137 = some (.scalar b))
    (h332 : env.vars 332 = some .erased)
    (equal : readPubkey s a = readPubkey s b) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_731 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_727 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 335 = some .erased ∧
      (∀ v, v < 333 → next.vars v = env.vars v) := by
  have result := SourcePubkeyEq.result_of_equal s a b equal
  refine ⟨?next, ?trace, ?h335, ?frame⟩
  case trace =>
    refine .step (.letCall (by
      simp only [evalRhs,evalAtoms,evalAtom,h326,h137,h332]
        <;> rfl)) ?_
    refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := true) (by rfl)
      (Or.inl result) _ _)) ?_
    exact .refl _
  case h335 => simp only [SourceReserve.lookup_bind,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 333 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 333 (by decide),neq 334 (by decide),neq 335 (by decide),↓reduceIte]

theorem rejects_c (s : SvmState) (sp a b : Ptr) (env : MonoEnv)
    (h326 : env.vars 326 = some (.scalar a))
    (h137 : env.vars 137 = some (.scalar b))
    (h332 : env.vars 332 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (different : readPubkey s a ≠ readPubkey s b) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_731 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have rep := SourcePubkeyEq.result_of_ne s a b different
  refine .step (.letCall (by
    simp only [evalRhs,evalAtoms,evalAtom,h326,h137,h332]
      <;> rfl)) ?_
  refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := false) (by rfl)
    rep _ _)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationMemberKeysRest
