import VaultV1.Proofs.MachineLinkedHostFrontier

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineLinkedRuntimeFrontier
open ArtifactMachine

/-- Full optimized-program runtime admissibility follows from host frames only
at the two native CPI call sites. Rent, all PDA calls, every ordinary memory
site, the stack frame and initial runtime fields are already proved. -/
theorem of_remaining (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (pending : ∀ f fc d saved dst sym args ss ir env,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
        f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      MachineLinkedHostFrontier.remaining sym →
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
  apply MachineLinkedRuntimeBase.of_host c metas signers ix programId handler linked bounds bounded
  intro f fc d saved dst sym args ss ir env reach mem rv mem' env' agree
  rcases MachineLinkedHostFrontier.reached_or_remaining c metas signers ix
    programId handler linked bounds bounded reach mem rv mem' env' agree with left | safe
  · exact pending f fc d saved dst sym args ss ir env reach left mem rv mem' env' agree
  · exact safe

end VaultV1.Proofs.MachineLinkedRuntimeFrontier
