import VaultV1.Proofs.SourceSquadsConfigurationZeroFirst
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationZeroRest
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by decide +kernel

theorem accepts_second (s : SvmState) (sp base : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h396 : env.vars 396 = some (.scalar base))
    (h11 : env.vars 11 = some (.scalar 8))
    (h399 : env.vars 399 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (zero : s.readU64 (base + 8) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_848 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_843 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 401 = some (.scalar (base + 8)) ∧
      next.vars 404 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 401 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h401, ?h404, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h11] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 8) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h399,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
        evalPrim,SourceHelpers.word_mask,zero,
        ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,zero,boolW,beq_iff_eq,↓reduceIte]
  case h401 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      SourceHelpers.word_mask]
  case h404 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 401 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 401 (by decide), neq 402 (by decide), neq 403 (by decide), neq 404 (by decide), neq 405 (by decide),↓reduceIte]

theorem rejects_second (s : SvmState) (sp base : Ptr) (env : MonoEnv)
    (h396 : env.vars 396 = some (.scalar base))
    (h11 : env.vars 11 = some (.scalar 8))
    (h399 : env.vars 399 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (nonzero : s.readU64 (base + 8) ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_848 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h11] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 8) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h399,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
      evalPrim,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
  refine .step (.casesTake (by
    have nz : (s.readU64 (base + 8) == 0) = false :=
      beq_eq_false_iff_ne.mpr nonzero
    simp only [casesTarget,SourceReserve.lookup_bind,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes,nz,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem accepts_third (s : SvmState) (sp base : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h396 : env.vars 396 = some (.scalar base))
    (h161 : env.vars 161 = some (.scalar 16))
    (h404 : env.vars 404 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (zero : s.readU64 (base + 16) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_843 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_838 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 406 = some (.scalar (base + 16)) ∧
      next.vars 409 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 406 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h406, ?h409, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h161] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 16) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h404,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
        evalPrim,SourceHelpers.word_mask,zero,
        ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,zero,boolW,beq_iff_eq,↓reduceIte]
  case h406 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      SourceHelpers.word_mask]
  case h409 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 406 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 406 (by decide), neq 407 (by decide), neq 408 (by decide), neq 409 (by decide), neq 410 (by decide),↓reduceIte]

theorem rejects_third (s : SvmState) (sp base : Ptr) (env : MonoEnv)
    (h396 : env.vars 396 = some (.scalar base))
    (h161 : env.vars 161 = some (.scalar 16))
    (h404 : env.vars 404 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (nonzero : s.readU64 (base + 16) ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_843 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h161] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 16) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h404,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
      evalPrim,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
  refine .step (.casesTake (by
    have nz : (s.readU64 (base + 16) == 0) = false :=
      beq_eq_false_iff_ne.mpr nonzero
    simp only [casesTarget,SourceReserve.lookup_bind,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes,nz,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem accepts_fourth (s : SvmState) (sp base : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h396 : env.vars 396 = some (.scalar base))
    (h168 : env.vars 168 = some (.scalar 24))
    (h409 : env.vars 409 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (zero : s.readU64 (base + 24) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_838 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_833 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 411 = some (.scalar (base + 24)) ∧
      next.vars 414 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 411 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h411, ?h414, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h168] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 24) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h409,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
        evalPrim,SourceHelpers.word_mask,zero,
        ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,zero,boolW,beq_iff_eq,↓reduceIte]
  case h411 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      SourceHelpers.word_mask]
  case h414 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 411 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 411 (by decide), neq 412 (by decide), neq 413 (by decide), neq 414 (by decide), neq 415 (by decide),↓reduceIte]

theorem rejects_fourth (s : SvmState) (sp base : Ptr) (env : MonoEnv)
    (h396 : env.vars 396 = some (.scalar base))
    (h168 : env.vars 168 = some (.scalar 24))
    (h409 : env.vars 409 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (nonzero : s.readU64 (base + 24) ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_838 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h396,h168] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (base + 24) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h409,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h273,
      evalPrim,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes] <;> rfl)) ?_
  refine .step (.casesTake (by
    have nz : (s.readU64 (base + 24) == 0) = false :=
      beq_eq_false_iff_ne.mpr nonzero
    simp only [casesTarget,SourceReserve.lookup_bind,SourceHelpers.word_mask,
      ← svmState_readU64_eq_loadBytes,nz,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationZeroRest
