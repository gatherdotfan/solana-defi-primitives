import VaultV1.Proofs.SourceInitializationGuards
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAllocationSystem

theorem accepts (s : SvmState) (sp system : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8)))
    (h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16)))
    (h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24)))
    (h515 : env.vars 515 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (systemKey : Create.SystemKey s system) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_550 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_537 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 527 = some .erased ∧
      (∀ v, v < 516 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  obtain ⟨a,b,c,d⟩ := systemKey
  simp only [UInt64.add_zero] at a
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine .step (.letVal (SourceReserve.load64_rhs _ _ 257 515 (AccountView.keyPtr system) h257 h515)) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 261 518 (AccountView.keyPtr system + 8)
        (by simp [MonoEnv.bind, h261]) (by rfl))) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 265 521 (AccountView.keyPtr system + 16)
        (by simp [MonoEnv.bind, h265]) (by rfl))) ?_
      source_steps
      refine .step (.letVal (SourceReserve.load64_rhs _ _ 269 524 (AccountView.keyPtr system + 24)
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
      have neq (n : Nat) (bound : 516 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 516 ∧ v ≠ 517 ∧ v ≠ 518 ∧ v ≠ 519 ∧ v ≠ 520 ∧ v ≠ 521 ∧
          v ≠ 522 ∧ v ≠ 523 ∧ v ≠ 524 ∧ v ≠ 525 ∧ v ≠ 526 ∧ v ≠ 527 ∧ v ≠ 528 ∧
          v ≠ 529 ∧ v ≠ 530 ∧ v ≠ 531 :=
        ⟨neq 516 (by decide), neq 517 (by decide), neq 518 (by decide), neq 519 (by decide),
          neq 520 (by decide), neq 521 (by decide), neq 522 (by decide), neq 523 (by decide),
          neq 524 (by decide), neq 525 (by decide), neq 526 (by decide), neq 527 (by decide),
          neq 528 (by decide), neq 529 (by decide), neq 530 (by decide), neq 531 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

def keyWords (s : SvmState) (system : Ptr) : UInt64 :=
  s.readU64 (AccountView.keyPtr system) ||| s.readU64 (AccountView.keyPtr system + 8) |||
    s.readU64 (AccountView.keyPtr system + 16) ||| s.readU64 (AccountView.keyPtr system + 24)

theorem nonzero_of_invalid (s : SvmState) (system : Ptr) (invalid : ¬ Create.SystemKey s system) :
    keyWords s system ≠ 0 := by
  intro zero
  apply invalid
  simpa [keyWords, Create.SystemKey, and_assoc] using zero

/-- The actual public source rejects a non-System key before its first Allocate write. -/
theorem source_rejects (s : SvmState) (system vault seeds buffer : Ptr)
    (invalid : ¬ Create.SystemKey s system) :
    allocateVault system vault seeds buffer s = .err Err.incorrectProgramId s := by
  have different := nonzero_of_invalid s system invalid
  have run : requireSystemProgram system s = .err Err.incorrectProgramId s := by
    simp only [requireSystemProgram, loadU64, rawLoadU64, Bind.bind, SolanaM.bind,
      UInt64.add_zero]
    change (SolanaM.require (keyWords s system == 0) Err.incorrectProgramId) s = _
    simp [SolanaM.require, SolanaM.fail, different]
  simp only [allocateVault, Bind.bind, SolanaM.bind, run]

theorem rejects (s : SvmState) (sp system : Ptr) (env : MonoEnv)
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8)))
    (h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16)))
    (h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24)))
    (h515 : env.vars 515 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (invalid : ¬ Create.SystemKey s system) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_550 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.incorrectProgramId,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 257 515 (AccountView.keyPtr system) h257 h515)) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 261 518 (AccountView.keyPtr system + 8)
    (by simp [MonoEnv.bind, h261]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 265 521 (AccountView.keyPtr system + 16)
    (by simp [MonoEnv.bind, h265]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 269 524 (AccountView.keyPtr system + 24)
    (by simp [MonoEnv.bind, h269]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
    rfl)) ?_
  have different := nonzero_of_invalid s system invalid
  simp only [keyWords] at different
  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, beq_iff_eq,
    boolW, different, ↓reduceIte]
  source_steps

end VaultV1.Proofs.SourceAllocationSystem
