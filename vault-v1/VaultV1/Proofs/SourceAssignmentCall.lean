import VaultV1.Proofs.SourceAssignmentWire
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAssignmentCall

/-- Exact source Assign adapter, retaining the actual runtime outcome. -/
theorem source_run (s : SvmState) (system vault programId seeds buffer : Ptr)
    (systemKey : Create.SystemKey s system) :
    SourceInitializationTail.assignRaw system vault programId seeds buffer s =
      sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
        (Create.assignmentState s system vault programId seeds buffer) := by
  have checked : requireSystemProgram system s = .ok () s := by
    rw [requireSystemProgram_eq]
    exact (Create.system_ok_iff ..).mpr ⟨systemKey, rfl⟩
  have signer : Token2022.writeSignerGroup (buffer + 152) seeds 3 s =
      .ok () (Create.signerState s buffer seeds) := by
    simp [Token2022.writeSignerGroup, Create.signerState, SolanaM.require, MAX_PDA_SEEDS,
      Bind.bind, SolanaM.bind, SolanaM.pure, storeU64, rawStoreU64]
  simp only [SourceInitializationTail.assignRaw, Bind.bind, SolanaM.bind, checked, signer,
    storeU32, rawStoreU32, Create.copy_run]
  rfl

theorem source_rejects (s : SvmState) (system vault programId seeds buffer : Ptr)
    (invalid : ¬ Create.SystemKey s system) :
    SourceInitializationTail.assignRaw system vault programId seeds buffer s =
      .err Err.incorrectProgramId s := by
  have different := SourceAllocationSystem.nonzero_of_invalid s system invalid
  have run : requireSystemProgram system s = .err Err.incorrectProgramId s := by
    simp only [requireSystemProgram, loadU64, rawLoadU64, Bind.bind, SolanaM.bind,
      UInt64.add_zero]
    change (SolanaM.require (SourceAllocationSystem.keyWords s system == 0) Err.incorrectProgramId) s = _
    simp [SolanaM.require, SolanaM.fail, different]
  simp only [SourceInitializationTail.assignRaw, Bind.bind, SolanaM.bind, run]

theorem normal (s t : SvmState) (buffer sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h533 : env.vars 533 = some (.scalar buffer))
    (h567 : env.vars 567 = some (.scalar (buffer + 56)))
    (h19 : env.vars 19 = some (.scalar 1))
    (h537 : env.vars 537 = some (.scalar (buffer + 152)))
    (run : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .ok rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_440 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_439 (env.bind 652 (.scalar rc)) kont ⟨t.mem,t.toMeta,sp⟩) :=
  .step (.letVal (SourceHostCalls.cpi_ok _ _ env 533 567 19 537 19
    buffer (buffer + 56) 1 (buffer + 152) 1 s t sp rc h533 h567 h19 h537 h19 run)) (.refl _)

theorem abort (s t : SvmState) (buffer sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h533 : env.vars 533 = some (.scalar buffer))
    (h567 : env.vars 567 = some (.scalar (buffer + 56)))
    (h19 : env.vars 19 = some (.scalar 1))
    (h537 : env.vars 537 = some (.scalar (buffer + 152)))
    (run : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .err rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_440 env kont ⟨s.mem,s.toMeta,sp⟩)
      .trapped :=
  .step (.letTrap (SourceHostCalls.cpi_abort _ _ env 533 567 19 537 19
    buffer (buffer + 56) 1 (buffer + 152) 1 s t sp rc h533 h567 h19 h537 h19 run)) (.refl _)

end VaultV1.Proofs.SourceAssignmentCall
