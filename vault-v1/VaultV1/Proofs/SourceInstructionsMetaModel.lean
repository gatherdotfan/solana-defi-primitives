import VaultV1.Proofs.SourceInstructionsData
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsMetaModel

theorem key_run (s : SvmState) (left right error : Ptr) :
    requireKeyEq left right error s =
      if readPubkey s left = readPubkey s right then .ok () s else .err error s := by
  have eq : pubkeyEq left right s =
      .ok (decide (readPubkey s left = readPubkey s right)) s :=
    (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩
  simp only [requireKeyEq,Bind.bind,SolanaM.bind,eq,SolanaM.require,decide_eq_true_eq]
  split <;> rfl

theorem signer_run (s : SvmState) (descriptor key : Ptr) :
    requireTransactionSigner descriptor key s =
      if s.mem descriptor &&& 1 = 0 then .err Err.missingRequiredSignature s
      else if readPubkey s (descriptor + 1) = readPubkey s key then .ok () s
      else .err Err.invalidAccountData s := by
  simp only [requireTransactionSigner,loadU8,rawLoadU8,Bind.bind,SolanaM.bind,
    SolanaM.require,SvmState.readU8]
  by_cases flag : s.mem descriptor &&& 1 = 0
  · simp [flag,SolanaM.fail]
  · simp [flag,SolanaM.pure,key_run]

/-- The actual final sysvar checks, including exact first-error ordering. -/
theorem source_run (s : SvmState) (account start keyA keyB keyC programId : Ptr) :
    SourceInstructionsData.signerChecks account start keyA keyB keyC programId s =
      if readPubkey s (SourceInstructionsBounds.data account + (start + 264)) ≠ readPubkey s programId then
        .err Err.invalidArgument s
      else if s.mem (SourceInstructionsBounds.data account + start + 99) &&& 1 = 0 then
        .err Err.missingRequiredSignature s
      else if readPubkey s (SourceInstructionsBounds.data account + start + 99 + 1) ≠ readPubkey s keyA then
        .err Err.invalidAccountData s
      else if s.mem (SourceInstructionsBounds.data account + start + 132) &&& 1 = 0 then
        .err Err.missingRequiredSignature s
      else if readPubkey s (SourceInstructionsBounds.data account + start + 132 + 1) ≠ readPubkey s keyB then
        .err Err.invalidAccountData s
      else if s.mem (SourceInstructionsBounds.data account + start + 165) &&& 1 = 0 then
        .err Err.missingRequiredSignature s
      else if readPubkey s (SourceInstructionsBounds.data account + start + 165 + 1) ≠ readPubkey s keyC then
        .err Err.invalidAccountData s
      else .ok () s := by
  simp only [SourceInstructionsData.signerChecks,Bind.bind,SolanaM.bind,key_run,signer_run]
  by_cases p : readPubkey s (SourceInstructionsBounds.data account + (start + 264)) = readPubkey s programId <;> simp_all
  by_cases a : s.mem (SourceInstructionsBounds.data account + start + 99) &&& 1 = 0 <;> simp_all
  by_cases ka : readPubkey s (SourceInstructionsBounds.data account + start + 99 + 1) = readPubkey s keyA <;> simp_all
  by_cases b : s.mem (SourceInstructionsBounds.data account + start + 132) &&& 1 = 0 <;> simp_all
  by_cases kb : readPubkey s (SourceInstructionsBounds.data account + start + 132 + 1) = readPubkey s keyB <;> simp_all

end VaultV1.Proofs.SourceInstructionsMetaModel
