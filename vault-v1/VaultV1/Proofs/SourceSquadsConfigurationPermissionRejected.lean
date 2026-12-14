import VaultV1.Proofs.SourceSquadsConfigurationPermissionGuards
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionRejected

private theorem not_lt8 (a : UInt8) (h : ¬ a < 8) : ¬ a.toUInt64 < 8 := by
  intro lt
  apply h
  apply UInt8.lt_iff_toNat_lt.mpr
  exact UInt64.lt_iff_toNat_lt.mp lt

private theorem lt8 (a : UInt8) (h : a < 8) : a.toUInt64 < 8 := by
  apply UInt64.lt_iff_toNat_lt.mpr
  simpa using UInt8.lt_iff_toNat_lt.mp h

private theorem byte_and_two (n : UInt8) : n.toUInt64 &&& 2 = (n &&& 2).toUInt64 := by rfl
private theorem byte_or (a b : UInt8) : a.toUInt64 ||| b.toUInt64 = (a ||| b).toUInt64 := by rfl

theorem rejects_a_large (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (a : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (large : ¬ a < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_717 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      not_lt8 a large,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
theorem rejects_b_large (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (b : UInt8)
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (large : ¬ b < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_708 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h343,h349] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      not_lt8 b large,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_b_no_vote (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (b : UInt8)
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h351 : env.vars 351 = some (.scalar 2))
    (h348 : env.vars 348 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (small : b < 8) (noVote : b &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_708 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h343,h349] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      lt8 b small,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h343,h351] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28] <;> rfl)) ?_
  refine .step (.casesTake (by
    have zero : b.toUInt64 &&& 2 &&& 255 &&& 255 = 0 := by
      rw [UInt64.and_assoc, UInt64.and_assoc, UInt64.and_self]
      simp [byte_and_two,noVote]
    simp [casesTarget,SourceReserve.lookup_bind,zero,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_a_no_vote (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (a : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h348 : env.vars 348 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (small : a < 8) (noVote : a &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_717 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      lt8 a small,boolW] <;> rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28] <;> rfl)) ?_
  refine .step (.casesTake (by
    have zero : a.toUInt64 &&& 2 &&& 255 &&& 255 = 0 := by
      rw [UInt64.and_assoc, UInt64.and_assoc, UInt64.and_self]
      simp [byte_and_two,noVote]
    simp [casesTarget,SourceReserve.lookup_bind,zero,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
theorem rejects_ab (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (a b : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (bad : a ||| b ≠ 7) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_694 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h339,h343] <;> rfl)) ?_
  refine .step (.letVal (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind] <;> rfl)) ?_
  refine .step (.casesTake (by
    have neq : (a ||| b).toUInt64 ≠ (7 : UInt8).toUInt64 := by
      intro eq
      exact bad (UInt8.toUInt64_inj.mp eq)
    have nz : (a.toUInt64 ||| b.toUInt64) &&& 255 &&& 255 ≠ (7 : UInt8).toUInt64 := by
      rw [← UInt8.toUInt64_or, SourceHelpers.byte_mask, SourceHelpers.byte_mask]
      exact neq
    have neqb := beq_eq_false_iff_ne.mpr nz
    simp only [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,neqb,boolW,↓reduceIte] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_ac (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (a c : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h361 : env.vars 361 = some (.scalar 7))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (bad : a ||| c ≠ 7) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_690 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h339,h347] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h361] <;> rfl)) ?_
  refine .step (.casesTake (by
    have neq : (a ||| c).toUInt64 ≠ (7 : UInt8).toUInt64 := by
      intro eq
      exact bad (UInt8.toUInt64_inj.mp eq)
    have nz : (a.toUInt64 ||| c.toUInt64) &&& 255 &&& 255 ≠ (7 : UInt8).toUInt64 := by
      rw [← UInt8.toUInt64_or, SourceHelpers.byte_mask, SourceHelpers.byte_mask]
      exact neq
    change (a.toUInt64 ||| c.toUInt64) &&& 255 &&& 255 ≠ 7 at nz
    have neqb := beq_eq_false_iff_ne.mpr nz
    have band7 : (7 : UInt64) &&& 255 = 7 := by decide
    simp only [casesTarget,SourceReserve.lookup_bind,band7,neqb,boolW,↓reduceIte] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_bc (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (b c : UInt8)
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h361 : env.vars 361 = some (.scalar 7))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (bad : b ||| c ≠ 7) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_687 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h343,h347] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h361] <;> rfl)) ?_
  refine .step (.casesTake (by
    have neq : (b ||| c).toUInt64 ≠ (7 : UInt8).toUInt64 := by
      intro eq
      exact bad (UInt8.toUInt64_inj.mp eq)
    have nz : (b.toUInt64 ||| c.toUInt64) &&& 255 &&& 255 ≠ (7 : UInt8).toUInt64 := by
      rw [← UInt8.toUInt64_or, SourceHelpers.byte_mask, SourceHelpers.byte_mask]
      exact neq
    change (b.toUInt64 ||| c.toUInt64) &&& 255 &&& 255 ≠ 7 at nz
    have neqb := beq_eq_false_iff_ne.mpr nz
    have band7 : (7 : UInt64) &&& 255 = 7 := by decide
    simp only [casesTarget,SourceReserve.lookup_bind,band7,neqb,boolW,↓reduceIte] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_c_large (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (c : UInt8)
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h348 : env.vars 348 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (large : ¬ c < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_701 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h347,h349] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      not_lt8 c large,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_c_no_vote (s : SvmState) (sp : Ptr) (env : MonoEnv)
    (c : UInt8)
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h351 : env.vars 351 = some (.scalar 2))
    (h348 : env.vars 348 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (small : c < 8) (noVote : c &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_701 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,h347,h349] <;> rfl)) ?_
  refine .step (.casesTake (by
    simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
      lt8 c small,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h347,h351] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28] <;> rfl)) ?_
  refine .step (.casesTake (by
    have zero : c.toUInt64 &&& 2 &&& 255 &&& 255 = 0 := by
      rw [UInt64.and_assoc, UInt64.and_assoc, UInt64.and_self]
      simp [byte_and_two,noVote]
    simp [casesTarget,SourceReserve.lookup_bind,zero,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72,h348] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationPermissionRejected
