import VaultV1.Proofs.SourceSquadsConfigurationDistinctRest
import VaultV1.Proofs.SourcePubkeyEq
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMemberKeys

theorem accepts_a (s : SvmState) (sp data keyA : Ptr) (offset : UInt64)
    (env : MonoEnv) (kont : MonoKont)
    (h292 : env.vars 292 = some (.scalar data))
    (h303 : env.vars 303 = some (.scalar offset))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h321 : env.vars 321 = some .erased)
    (equal : readPubkey s (data + offset) = readPubkey s keyA) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_744 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_735 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 322 = some (.scalar (data + offset)) ∧
      next.vars 324 = some (.scalar (data + offset + 33)) ∧
      next.vars 326 = some (.scalar (data + offset + 66)) ∧
      next.vars 329 = some .erased ∧
      (∀ v, v < 322 → next.vars v = env.vars v) := by
  have result := SourcePubkeyEq.result_of_equal s (data + offset) keyA equal
  refine ⟨?next, ?trace, ?h322, ?h324, ?h326, ?h329, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h292,h303] <;> rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letCall (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h132,h321]
        <;> rfl)) ?_
    refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := true)
      (by simp only [SourceReserve.lookup_bind,SourceHelpers.word_mask,
        Nat.reduceEqDiff,↓reduceIte])
      (Or.inl result) _ _)) ?_
    exact .refl _
  case h322 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      SourceHelpers.word_mask]
  case h324 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      SourceHelpers.word_mask]
  case h326 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      SourceHelpers.word_mask]
  case h329 => simp only [SourceReserve.lookup_bind,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 322 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 322 (by decide),neq 323 (by decide),neq 324 (by decide),
      neq 325 (by decide),neq 326 (by decide),neq 327 (by decide),
      neq 328 (by decide),neq 329 (by decide),↓reduceIte]

theorem rejects_a (s : SvmState) (sp data keyA : Ptr) (offset : UInt64)
    (env : MonoEnv)
    (h292 : env.vars 292 = some (.scalar data))
    (h303 : env.vars 303 = some (.scalar offset))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h321 : env.vars 321 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (different : readPubkey s (data + offset) ≠ readPubkey s keyA) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_744 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have rep := SourcePubkeyEq.result_of_ne s (data + offset) keyA different
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h292,h303] <;> rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letCall (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h132,h321]
      <;> rfl)) ?_
  refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.casesTake (SourcePubkeyEq.cases_bool (b := false)
    (by simp only [SourceReserve.lookup_bind,SourceHelpers.word_mask,
      Nat.reduceEqDiff,↓reduceIte]) rep _ _)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72]
      <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationMemberKeys
