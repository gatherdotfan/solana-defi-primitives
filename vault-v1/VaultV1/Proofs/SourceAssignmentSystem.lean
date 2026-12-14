import VaultV1.Proofs.SourceAllocationCall
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAssignmentSystem

theorem accepts (s : SvmState) (sp system : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8)))
    (h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16)))
    (h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24)))
    (h593 : env.vars 593 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (systemKey : Create.SystemKey s system) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_483 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_470 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 606 = some .erased ∧
      (∀ v, v < 595 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  obtain ⟨a,b,c,d⟩ := systemKey
  simp only [UInt64.add_zero] at a
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine .step (.letVal (SourceReserve.load64_rhs _ _ 257 593 (AccountView.keyPtr system) h257 h593)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 261 597 (AccountView.keyPtr system + 8)
        (by simp [MonoEnv.bind, h261]) (by rfl))) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 265 600 (AccountView.keyPtr system + 16)
        (by simp [MonoEnv.bind, h265]) (by rfl))) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 269 603 (AccountView.keyPtr system + 24)
        (by simp [MonoEnv.bind, h269]) (by rfl))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
        rfl)) ?_
      simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, a,b,c,d]
      source_steps
    · rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 595 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 595 ∧ v ≠ 596 ∧ v ≠ 597 ∧ v ≠ 598 ∧ v ≠ 599 ∧ v ≠ 600 ∧
          v ≠ 601 ∧ v ≠ 602 ∧ v ≠ 603 ∧ v ≠ 604 ∧ v ≠ 605 ∧ v ≠ 606 ∧ v ≠ 607 ∧
          v ≠ 608 ∧ v ≠ 609 ∧ v ≠ 610 :=
        ⟨neq 595 (by decide), neq 596 (by decide), neq 597 (by decide), neq 598 (by decide),
          neq 599 (by decide), neq 600 (by decide), neq 601 (by decide), neq 602 (by decide),
          neq 603 (by decide), neq 604 (by decide), neq 605 (by decide), neq 606 (by decide),
          neq 607 (by decide), neq 608 (by decide), neq 609 (by decide), neq 610 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

theorem rejects (s : SvmState) (sp system : Ptr) (env : MonoEnv)
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8)))
    (h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16)))
    (h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24)))
    (h593 : env.vars 593 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (invalid : ¬ Create.SystemKey s system) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_483 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.incorrectProgramId,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 257 593 (AccountView.keyPtr system) h257 h593)) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 261 597 (AccountView.keyPtr system + 8)
    (by simp [MonoEnv.bind, h261]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 265 600 (AccountView.keyPtr system + 16)
    (by simp [MonoEnv.bind, h265]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 269 603 (AccountView.keyPtr system + 24)
    (by simp [MonoEnv.bind, h269]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
    rfl)) ?_
  have different := SourceAllocationSystem.nonzero_of_invalid s system invalid
  simp only [SourceAllocationSystem.keyWords] at different
  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, beq_iff_eq,
    boolW, different, ↓reduceIte]
  source_steps

end VaultV1.Proofs.SourceAssignmentSystem
