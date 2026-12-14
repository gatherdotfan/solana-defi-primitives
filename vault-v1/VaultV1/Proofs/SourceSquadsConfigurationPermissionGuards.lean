import VaultV1.Proofs.SourceSquadsConfigurationPermissionLoads
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionGuards

private theorem byte_and_two (n : UInt8) : n.toUInt64 &&& 2 = (n &&& 2).toUInt64 := by rfl
private theorem lt8 (a : UInt8) (h : a < 8) : a.toUInt64 < 8 := by
  apply UInt64.lt_iff_toNat_lt.mpr
  simpa using UInt8.lt_iff_toNat_lt.mp h
private theorem has_vote (a : UInt8) (h : a &&& 2 ≠ 0) : a.toUInt64 &&& 2 ≠ 0 := by
  rw [byte_and_two]
  intro zero
  exact h (UInt8.toUInt64_inj.mp zero)

theorem accepts_a (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (a : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h28 : env.vars 28 = some (.scalar 0))
    (small : a < 8)
    (vote : a &&& 2 ≠ 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_717 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_708 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar 8) ∧
      next.vars 351 = some (.scalar 2) ∧
      (∀ v, v < 349 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h349, ?h351, ?frame⟩
  case trace =>
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339] <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    refine .step (.casesTake (by
      simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
        lt8 a small,boolW] <;> rfl)) ?_
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339,h28]
            <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    refine .step (.casesTake (by
      have nz : a.toUInt64 &&& 2 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using has_vote a vote
      have nz2 : a.toUInt64 &&& 2 &&& 255 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using nz
      simp [casesTarget,SourceReserve.lookup_bind,nz2,boolW] <;> rfl)) ?_
    exact .refl _
  case h349 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case h351 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 349 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 349 (by decide),neq 350 (by decide),neq 351 (by decide),
      neq 352 (by decide),neq 353 (by decide),↓reduceIte]

theorem accepts_b (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (b : UInt8)
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h351 : env.vars 351 = some (.scalar 2))
    (h28 : env.vars 28 = some (.scalar 0))
    (small : b < 8)
    (vote : b &&& 2 ≠ 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_708 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_701 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      (∀ v, v < 354 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h343,h349] <;> rfl)) ?_
    refine .step (.casesTake (by
      simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
        lt8 b small,boolW] <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h343,h351]
        <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28]
        <;> rfl)) ?_
    refine .step (.casesTake (by
      have nz : b.toUInt64 &&& 2 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using has_vote b vote
      have nz2 : b.toUInt64 &&& 2 &&& 255 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using nz
      simp [casesTarget,SourceReserve.lookup_bind,nz2,boolW] <;> rfl)) ?_
    exact .refl _
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 354 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 354 (by decide),neq 355 (by decide),neq 356 (by decide),↓reduceIte]

theorem accepts_c (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (c : UInt8)
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h349 : env.vars 349 = some (.scalar 8))
    (h351 : env.vars 351 = some (.scalar 2))
    (h28 : env.vars 28 = some (.scalar 0))
    (small : c < 8)
    (vote : c &&& 2 ≠ 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_701 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_694 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      (∀ v, v < 357 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h347,h349] <;> rfl)) ?_
    refine .step (.casesTake (by
      simp [casesTarget,SourceReserve.lookup_bind,SourceHelpers.byte_mask,
        lt8 c small,boolW] <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h347,h351]
        <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28]
        <;> rfl)) ?_
    refine .step (.casesTake (by
      have nz : c.toUInt64 &&& 2 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using has_vote c vote
      have nz2 : c.toUInt64 &&& 2 &&& 255 &&& 255 ≠ 0 := by
        simpa [UInt64.and_assoc] using nz
      simp [casesTarget,SourceReserve.lookup_bind,nz2,boolW] <;> rfl)) ?_
    exact .refl _
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 357 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 357 (by decide),neq 358 (by decide),neq 359 (by decide),↓reduceIte]

private theorem byte_or (a b : UInt8) :
    a.toUInt64 ||| b.toUInt64 = (a ||| b).toUInt64 := by rfl

theorem accepts_ab (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (a b : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (ab : a ||| b = 7) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_694 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_690 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 361 = some (.scalar 7) ∧
      (∀ v, v < 360 → next.vars v = env.vars v) := by
  refine ⟨?next,?trace,?h361,?frame⟩
  case trace =>
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339,h343] <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.byte_mask,byte_or,ab,boolW,beq_iff_eq,↓reduceIte]
  case h361 => simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 360 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 360 (by decide),neq 361 (by decide),neq 362 (by decide),↓reduceIte]

theorem accepts_ac (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (a c : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (h361 : env.vars 361 = some (.scalar 7))
    (ac : a ||| c = 7) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_690 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_687 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      (∀ v, v < 363 → next.vars v = env.vars v) := by
  refine ⟨?next,?trace,?frame⟩
  case trace =>
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h339,h347,h361] <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.byte_mask,byte_or,ac,boolW,beq_iff_eq]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 363 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 363 (by decide),neq 364 (by decide),↓reduceIte]

theorem accepts_pairs (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (a b c : UInt8)
    (h339 : env.vars 339 = some (.scalar a.toUInt64))
    (h343 : env.vars 343 = some (.scalar b.toUInt64))
    (h347 : env.vars 347 = some (.scalar c.toUInt64))
    (ab : a ||| b = 7) (ac : a ||| c = 7) (bc : b ||| c = 7) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_694 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_684 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      (∀ v, v < 360 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?frame⟩
  case trace =>
    repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,
            h339,h343,h347] <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.byte_mask,byte_or,ab,ac,bc,
          boolW,beq_iff_eq,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 360 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 360 (by decide),neq 361 (by decide),neq 362 (by decide),
      neq 363 (by decide),neq 364 (by decide),neq 365 (by decide),
      neq 366 (by decide),↓reduceIte]
end VaultV1.Proofs.SourceSquadsConfigurationPermissionGuards
