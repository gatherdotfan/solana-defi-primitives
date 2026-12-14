import VaultV1.Proofs.SourceAllocationWire
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAllocationCall

/-- Exact source adapter execution through the actual native call, including
runtime aborts and nonzero normal return values. -/
theorem source_run (s : SvmState) (system vault seeds buffer : Ptr)
    (systemKey : Create.SystemKey s system) :
    allocateVault system vault seeds buffer s =
      match sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
          (Create.allocationState s system vault seeds buffer) with
      | .ok rc t => (SolanaM.require (rc == 0) rc) t
      | .err code t => .err code t := by
  have checked : requireSystemProgram system s = .ok () s := by
    rw [requireSystemProgram_eq]
    exact (Create.system_ok_iff ..).mpr ⟨systemKey, rfl⟩
  have signer : Token2022.writeSignerGroup (buffer + 152) seeds 3 s =
      .ok () (Create.signerState s buffer seeds) := by
    simp [Token2022.writeSignerGroup, Create.signerState, SolanaM.require, MAX_PDA_SEEDS,
      Bind.bind, SolanaM.bind, SolanaM.pure, storeU64, rawStoreU64]
  simp only [allocateVault, Bind.bind, SolanaM.bind, checked, signer]
  simp only [storeU32, rawStoreU32, storeU64, rawStoreU64, CPI.writeMeta,
    CPI.writeAccountInfo, CPI.writeInstruction, storeU8, rawStoreU8,
    AccountView.dataLen, rawLoadU64, rawLoadU8, Bind.bind, SolanaM.bind,
    Create.allocationState, Create.infoState, Create.metaState, Create.instructionState]
  cases call : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
    (Create.allocationState s system vault seeds buffer) with
  | ok rc t =>
    simp only [Create.allocationState, Create.infoState, Create.metaState,
      Create.instructionState] at call
    rw [call]
  | err code t =>
    simp only [Create.allocationState, Create.infoState, Create.metaState,
      Create.instructionState] at call
    rw [call]


theorem normal (s t : SvmState) (buffer sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h533 : env.vars 533 = some (.scalar buffer))
    (h567 : env.vars 567 = some (.scalar (buffer + 56)))
    (h19 : env.vars 19 = some (.scalar 1))
    (h537 : env.vars 537 = some (.scalar (buffer + 152)))
    (run : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .ok rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_490 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_489 (env.bind 591 (.scalar rc)) kont ⟨t.mem,t.toMeta,sp⟩) :=
  .step (.letVal (SourceHostCalls.cpi_ok _ _ env 533 567 19 537 19
    buffer (buffer + 56) 1 (buffer + 152) 1 s t sp rc h533 h567 h19 h537 h19 run)) (.refl _)

theorem abort (s t : SvmState) (buffer sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h533 : env.vars 533 = some (.scalar buffer))
    (h567 : env.vars 567 = some (.scalar (buffer + 56)))
    (h19 : env.vars 19 = some (.scalar 1))
    (h537 : env.vars 537 = some (.scalar (buffer + 152)))
    (run : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .err rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_490 env kont ⟨s.mem,s.toMeta,sp⟩)
      .trapped :=
  .step (.letTrap (SourceHostCalls.cpi_abort _ _ env 533 567 19 537 19
    buffer (buffer + 56) 1 (buffer + 152) 1 s t sp rc h533 h567 h19 h537 h19 run)) (.refl _)

theorem accepts (s : SvmState) (sp : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h591 : env.vars 591 = some (.scalar 0))
    (h273 : env.vars 273 = some (.scalar 0)) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_489 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_483 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 593 = some .erased ∧
      (∀ v, v < 591 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte,
              h591, h273] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
    · intro v small
      have a : v ≠ 591 := Nat.ne_of_lt small
      have b : v ≠ 592 := Nat.ne_of_lt (Nat.lt_trans small (by decide))
      have c : v ≠ 593 := Nat.ne_of_lt (Nat.lt_trans small (by decide))
      have d : v ≠ 594 := Nat.ne_of_lt (Nat.lt_trans small (by decide))
      simp only [SourceReserve.lookup_bind, a,b,c,d, ↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

theorem rejects (s : SvmState) (sp rc : Ptr) (env : MonoEnv)
    (h591 : env.vars 591 = some (.scalar rc))
    (h273 : env.vars 273 = some (.scalar 0)) (nonzero : rc ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_489 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨rc,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte,
          h591, h273] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
  simp only [SourceHelpers.word_mask, beq_iff_eq, boolW, nonzero, ↓reduceIte]
  source_steps
  simp only [beq_iff_eq, nonzero, ↓reduceIte]
  exact .refl _

end VaultV1.Proofs.SourceAllocationCall
