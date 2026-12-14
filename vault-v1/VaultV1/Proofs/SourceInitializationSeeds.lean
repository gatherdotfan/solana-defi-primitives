import VaultV1.Proofs.SourceInitializationTail
import VaultV1.Proofs.CreateInitialization
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationSeeds

/-- The actual extracted initializer constructs the namespace and seed descriptors
then reaches its real PDA syscall with exact source memory. Original live values
and lexical continuations are preserved; no syscall success is assumed. -/
theorem prepares (s : SvmState) (buf sp : Ptr) (recipient : AccountView) (env : MonoEnv) (kont : MonoKont)
    (h477 : env.vars 477 = some (.scalar buf))
    (h11 : env.vars 11 = some (.scalar 8))
    (h377 : env.vars 377 = some (.scalar 56))
    (h182 : env.vars 182 = some (.scalar 88))
    (h475 : env.vars 475 = some .erased)
    (h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient)))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h336 : env.vars 336 = some (.scalar 32)) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_585 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_568 next kont
          ⟨(Create.seedState buf s recipient).mem,(Create.seedState buf s recipient).toMeta,sp⟩) ∧
      next.vars 478 = some (.scalar (buf + 8)) ∧
      next.vars 479 = some (.scalar (buf + 56)) ∧
      next.vars 480 = some (.scalar (buf + 88)) ∧
      (∀ v, v < 478 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine .step (.letVal (SourceReserve.u64_add _ _ 477 11 buf 8 h477 h11)) ?_
      refine .step (.letVal (SourceReserve.u64_add _ _ 477 377 buf 56
        (by simp [MonoEnv.bind, h477]) (by simp [MonoEnv.bind, h377]))) ?_
      refine .step (.letVal (SourceReserve.u64_add _ _ 477 182 buf 88
        (by simp [MonoEnv.bind, h477]) (by simp [MonoEnv.bind, h182]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h477, h475]
        rfl)) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h477]
        rfl)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 478 11 ((buf + 8) &&& 18446744073709551615) 8
        (by rfl) (by simp [MonoEnv.bind, h11]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h11]
        rfl)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 478 161 ((buf + 8) &&& 18446744073709551615) 16
        (by rfl) (by simp [MonoEnv.bind, h161]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h472]
        rfl)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 478 168 ((buf + 8) &&& 18446744073709551615) 24
        (by rfl) (by simp [MonoEnv.bind, h168]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h336]
        rfl)) ?_
      source_steps
      simp only [Create.seedState, SourceMemory.writeU64_state, UInt64.add_zero,
        SourceHelpers.word_mask]
      exact .refl _
    · simp [MonoEnv.bind]
    · simp [MonoEnv.bind]
    · simp [MonoEnv.bind]
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 478 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 478 ∧ v ≠ 479 ∧ v ≠ 480 ∧ v ≠ 481 ∧ v ≠ 482 ∧ v ≠ 483 ∧
          v ≠ 484 ∧ v ≠ 485 ∧ v ≠ 486 ∧ v ≠ 487 ∧ v ≠ 488 ∧ v ≠ 489 ∧ v ≠ 490 ∧
          v ≠ 491 ∧ v ≠ 492 ∧ v ≠ 493 ∧ v ≠ 494 ∧ v ≠ 495 ∧ v ≠ 496 ∧ v ≠ 497 ∧
          v ≠ 498 ∧ v ≠ 499 := ⟨neq 478 (by decide), neq 479 (by decide), neq 480 (by decide), neq 481 (by decide),
          neq 482 (by decide), neq 483 (by decide), neq 484 (by decide), neq 485 (by decide),
          neq 486 (by decide), neq 487 (by decide), neq 488 (by decide), neq 489 (by decide),
          neq 490 (by decide), neq 491 (by decide), neq 492 (by decide), neq 493 (by decide),
          neq 494 (by decide), neq 495 (by decide), neq 496 (by decide), neq 497 (by decide),
          neq 498 (by decide), neq 499 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceInitializationSeeds
