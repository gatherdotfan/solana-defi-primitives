import VaultV1.Proofs.MachineLinkedAccessComplete

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineLinkedRuntimeBase
open ArtifactMachine

/-- Runtime admissibility for bounded linked-CPI input now reduces exactly to
the reached host-call frame field. The initial, reached-frame and ordinary
memory-access fields are discharged by operational proofs. -/
theorem of_host (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (host : ∀ f fc d saved dst sym args ss ir env,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
        f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      ∀ mem rv mem' env', MemAgreeOutside
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        ir.mem mem →
      SpillFrame
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env)
        ir.mem mem rv mem' env') :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked) := by
  obtain ⟨aligned, stackLo, stackHi, stackMin, accountLo, visible, rodata⟩ :=
    SourceLinkedCpiInput.runtime_base c metas signers ix programId handler linked
  exact {
    aligned := aligned
    stack_lo := stackLo
    stack_hi := stackHi
    stack_min := stackMin
    account_lo := accountLo
    account_visible := visible
    rodata := rodata
    frame := fun _ _ _ _ _ _ _ reach =>
      SourceLinkedCpiInput.reached_frame c metas signers ix programId handler linked reach
    access := fun _ _ _ _ _ _ _ _ reach =>
      MachineLinkedAccessComplete.reached_access c metas signers ix programId handler linked
        bounds bounded reach
    host := host
  }

end VaultV1.Proofs.MachineLinkedRuntimeBase
