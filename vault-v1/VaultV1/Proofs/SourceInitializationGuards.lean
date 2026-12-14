import VaultV1.Proofs.SourceInitializationPda
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationGuards

/-- Successful actual PDA guards append the canonical bump descriptor and reach
the real Allocate adapter, preserving every older live value and continuation. -/
theorem prepares_allocation (s : SvmState) (buf sp vault : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h500 : env.vars 500 = some (.scalar 0))
    (h273 : env.vars 273 = some (.scalar 0))
    (h12 : env.vars 12 = some (.scalar vault))
    (h11 : env.vars 11 = some (.scalar 8))
    (h479 : env.vars 479 = some (.scalar (buf + 56)))
    (h478 : env.vars 478 = some (.scalar (buf + 8)))
    (h480 : env.vars 480 = some (.scalar (buf + 88)))
    (h336 : env.vars 336 = some (.scalar 32))
    (h284 : env.vars 284 = some (.scalar 40))
    (h19 : env.vars 19 = some (.scalar 1))
    (canonical : readPubkey s (vault + 8) = readPubkey s (buf + 56)) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_567 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_550 next kont
          ⟨(Create.signedSeedState s buf).mem,(Create.signedSeedState s buf).toMeta,sp⟩) ∧
      next.vars 504 = some (.scalar (vault + 8)) ∧
      next.vars 515 = some .erased ∧
      (∀ v, v < 500 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine .step (.letVal (by simp only [evalRhs, evalAtoms, evalAtom, h500]; rfl)) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
        rfl)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 12 11 vault 8
        (by simp [MonoEnv.bind, h12]) (by simp [MonoEnv.bind, h11]))) ?_
      source_steps
      refine .step (.letCall (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h479]
        rfl)) ?_
      refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
      source_steps
      simp only [SourceHelpers.word_mask, SourcePubkeyEq.result_of_equal s _ _ canonical]
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 478 336 (buf + 8) 32
        (by simp [MonoEnv.bind, h478]) (by simp [MonoEnv.bind, h336]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h480]
        rfl)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 478 284 (buf + 8) 40
        (by simp [MonoEnv.bind, h478]) (by simp [MonoEnv.bind, h284]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h19]
        rfl)) ?_
      source_steps
      simp only [Create.signedSeedState, SourceMemory.writeU64_state, SourceHelpers.word_mask]
      exact .refl _
    · simp [MonoEnv.bind]
    · rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 500 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 500 ∧ v ≠ 501 ∧ v ≠ 502 ∧ v ≠ 503 ∧ v ≠ 504 ∧ v ≠ 505 ∧
          v ≠ 506 ∧ v ≠ 507 ∧ v ≠ 508 ∧ v ≠ 509 ∧ v ≠ 510 ∧ v ≠ 511 ∧ v ≠ 512 ∧
          v ≠ 513 ∧ v ≠ 514 ∧ v ≠ 515 :=
        ⟨neq 500 (by decide), neq 501 (by decide), neq 502 (by decide), neq 503 (by decide),
          neq 504 (by decide), neq 505 (by decide), neq 506 (by decide), neq 507 (by decide),
          neq 508 (by decide), neq 509 (by decide), neq 510 (by decide), neq 511 (by decide),
          neq 512 (by decide), neq 513 (by decide), neq 514 (by decide), neq 515 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

/-- A nonzero normal PDA result produces the actual explicit invalid-seeds error. -/
theorem rejects_result (s : SvmState) (sp rc : Ptr) (env : MonoEnv)
    (h500 : env.vars 500 = some (.scalar rc))
    (h273 : env.vars 273 = some (.scalar 0))
    (h435 : env.vars 435 = some (.scalar Err.invalidSeeds)) (nonzero : rc ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_567 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs, evalAtoms, evalAtom, h500]; rfl)) ?_
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
    rfl)) ?_
  simp only [SourceHelpers.word_mask, beq_iff_eq, boolW, nonzero, ↓reduceIte]
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h435]
    rfl)) ?_
  source_steps

/-- A mismatching actual vault key is rejected before signing descriptors or CPI. -/
theorem rejects_key (s : SvmState) (buf sp vault : Ptr) (env : MonoEnv)
    (h500 : env.vars 500 = some (.scalar 0))
    (h273 : env.vars 273 = some (.scalar 0))
    (h12 : env.vars 12 = some (.scalar vault))
    (h11 : env.vars 11 = some (.scalar 8))
    (h479 : env.vars 479 = some (.scalar (buf + 56)))
    (h435 : env.vars 435 = some (.scalar Err.invalidSeeds))
    (different : readPubkey s (vault + 8) ≠ readPubkey s (buf + 56)) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_567 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidSeeds,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs, evalAtoms, evalAtom, h500]; rfl)) ?_
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
    rfl)) ?_
  source_steps
  refine .step (.letVal (SourceReserve.u64_add _ _ 12 11 vault 8
    (by simp [MonoEnv.bind, h12]) (by simp [MonoEnv.bind, h11]))) ?_
  source_steps
  refine .step (.letCall (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h479]
    rfl)) ?_
  refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
  source_steps
  simp only [SourceHelpers.word_mask]
  have value := SourcePubkeyEq.result_of_ne s _ _ different
  refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) value _ _)) ?_
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h435]
    rfl)) ?_
  source_steps

end VaultV1.Proofs.SourceInitializationGuards
