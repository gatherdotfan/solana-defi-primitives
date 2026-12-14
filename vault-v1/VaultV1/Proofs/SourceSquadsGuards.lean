import VaultV1.Proofs.SourceSquadsCustody
import VaultV1.Proofs.SourceInstructionsMetaModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsGuards

theorem multisig_accepts (s : SvmState) (buf sp multisig bumpOff : Ptr)
    (env : MonoEnv) (kont : MonoKont)
    (h431 : env.vars 431 = some (.scalar (0)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h42 : env.vars 42 = some (.scalar (multisig)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h292 : env.vars 292 = some (.scalar (multisig + 88)))
    (h301 : env.vars 301 = some (.scalar (bumpOff)))
    (h376 : env.vars 376 = some (.scalar (buf + 49)))
    (canonical : readPubkey s (multisig + 8) = readPubkey s (buf + 120))
    (bump : s.mem (multisig + 88 + bumpOff) = s.mem (buf + 49))
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_632 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_613 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 435 = some (.scalar (Err.invalidSeeds)) ∧
      next.vars 436 = some (.scalar (multisig + 8)) ∧
      next.vars 440 = some (.scalar (multisig + 88 + bumpOff)) ∧
      next.vars 446 = some (.erased) ∧
      (∀ v, v < 431 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h431,h273,h42,h11,h380,h292,h301,h376] <;> rfl)) ?_
        | (refine .step (.letCall (by
             simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
               h380] <;> rfl)) ?_
           refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,SourcePubkeyEq.result_of_equal s _ _ canonical,bump,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 431 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 431 (by decide), neq 432 (by decide), neq 433 (by decide), neq 434 (by decide), neq 435 (by decide), neq 436 (by decide), neq 437 (by decide), neq 438 (by decide), neq 439 (by decide), neq 440 (by decide), neq 441 (by decide), neq 442 (by decide), neq 443 (by decide), neq 444 (by decide), neq 445 (by decide), neq 446 (by decide), neq 447 (by decide), ↓reduceIte]
    · rfl

theorem multisig_rejects_result (s : SvmState) (sp rc : Ptr)
    (env : MonoEnv)
    (h431 : env.vars 431 = some (.scalar (rc)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (nonzero : rc ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h431,h273] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,boolW,beq_iff_eq,nonzero,↓reduceIte]

theorem multisig_rejects_key (s : SvmState) (buf sp multisig : Ptr)
    (env : MonoEnv)
    (h431 : env.vars 431 = some (.scalar (0)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h42 : env.vars 42 = some (.scalar (multisig)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (different : readPubkey s (multisig + 8) ≠ readPubkey s (buf + 120))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h431,h273,h42,h11,h380] <;> rfl)) ?_
    | (refine .step (.letCall (by
         simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
           h380] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl)
        (SourcePubkeyEq.result_of_ne s _ _ different) _ _)) ?_
    | simp only [SourceHelpers.word_mask,boolW,beq_iff_eq,↓reduceIte]

theorem multisig_rejects_bump (s : SvmState) (buf sp multisig bumpOff : Ptr)
    (env : MonoEnv)
    (h431 : env.vars 431 = some (.scalar (0)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h42 : env.vars 42 = some (.scalar (multisig)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h292 : env.vars 292 = some (.scalar (multisig + 88)))
    (h301 : env.vars 301 = some (.scalar (bumpOff)))
    (h376 : env.vars 376 = some (.scalar (buf + 49)))
    (canonical : readPubkey s (multisig + 8) = readPubkey s (buf + 120))
    (bump : s.mem (multisig + 88 + bumpOff) ≠ s.mem (buf + 49))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h431,h273,h42,h11,h380,h292,h301,h376] <;> rfl)) ?_
    | (refine .step (.letCall (by
         simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
           h380] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,UInt8.toUInt64_inj,SourcePubkeyEq.result_of_equal s _ _ canonical,bump,↓reduceIte]

theorem custody_accepts (s : SvmState) (buf sp custody workspace : Ptr)
    (env : MonoEnv) (kont : MonoKont)
    (h468 : env.vars 468 = some (.scalar (0)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h39 : env.vars 39 = some (.scalar (custody)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h6 : env.vars 6 = some (.scalar (workspace)))
    (canonical : readPubkey s (custody + 8) = readPubkey s (buf + 120))
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_598 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_585 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 472 = some (.scalar (custody + 8)) ∧
      next.vars 475 = some (.erased) ∧
      next.vars 476 = some (.scalar (184)) ∧
      next.vars 477 = some (.scalar (workspace + 184)) ∧
      (∀ v, v < 468 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h468,h273,h39,h11,h380,h6] <;> rfl)) ?_
        | (refine .step (.letCall (by
             simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
               h380] <;> rfl)) ?_
           refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,boolW,beq_iff_eq,SourcePubkeyEq.result_of_equal s _ _ canonical,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,↓reduceIte,SourceHelpers.word_mask] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 468 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 468 (by decide), neq 469 (by decide), neq 470 (by decide), neq 471 (by decide), neq 472 (by decide), neq 473 (by decide), neq 474 (by decide), neq 475 (by decide), neq 476 (by decide), neq 477 (by decide), ↓reduceIte]
    · rfl

theorem custody_rejects_result (s : SvmState) (sp rc : Ptr)
    (env : MonoEnv)
    (h468 : env.vars 468 = some (.scalar (rc)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h435 : env.vars 435 = some (.scalar (Err.invalidSeeds)))
    (nonzero : rc ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_598 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h468,h273,h435] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,boolW,beq_iff_eq,nonzero,↓reduceIte]

theorem custody_rejects_key (s : SvmState) (buf sp custody : Ptr)
    (env : MonoEnv)
    (h468 : env.vars 468 = some (.scalar (0)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h39 : env.vars 39 = some (.scalar (custody)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h435 : env.vars 435 = some (.scalar (Err.invalidSeeds)))
    (different : readPubkey s (custody + 8) ≠ readPubkey s (buf + 120))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_598 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h468,h273,h39,h11,h380,h435] <;> rfl)) ?_
    | (refine .step (.letCall (by
         simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
           h380] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl)
        (SourcePubkeyEq.result_of_ne s _ _ different) _ _)) ?_
    | simp only [SourceHelpers.word_mask,boolW,beq_iff_eq,↓reduceIte]

theorem marker_accepts (s : SvmState) (sp custody : Ptr)
    (env : MonoEnv) (kont : MonoKont)
    (h39 : env.vars 39 = some (.scalar (custody)))
    (h348 : env.vars 348 = some (.erased))
    (h73 : env.vars 73 = some (.scalar (255)))
    (marker : s.mem custody = ABI.nonDupMarker)
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_684 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_680 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 369 = some (.erased) ∧
      (∀ v, v < 367 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h39,h348,h73] <;> rfl)) ?_
            | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.byte_mask,← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,marker]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 367 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 367 (by decide), neq 368 (by decide), neq 369 (by decide), neq 370 (by decide), ↓reduceIte]
    · rfl

theorem marker_rejects (s : SvmState) (sp custody : Ptr)
    (env : MonoEnv)
    (h39 : env.vars 39 = some (.scalar (custody)))
    (h348 : env.vars 348 = some (.erased))
    (h73 : env.vars 73 = some (.scalar (255)))
    (h72 : env.vars 72 = some (.scalar (Err.invalidAccountData)))
    (marker : s.mem custody ≠ ABI.nonDupMarker)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_684 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h39,h348,h73,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.byte_mask,← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,(show (255 : UInt64) &&& 255 = ABI.nonDupMarker.toUInt64 by decide),UInt8.toUInt64_inj,marker,↓reduceIte]

end VaultV1.Proofs.SourceSquadsGuards
