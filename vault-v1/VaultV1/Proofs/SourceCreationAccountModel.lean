import VaultV1.Proofs.SourceInstructionsComplete
import VaultV1.Proofs.SourceAllocationSystem
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAccountModel

/-- Actual creation checks between transaction authentication and Rent. -/
def checks (vault recipient system : AccountView) : SolanaM Unit := do
  requireSystemProgram system
  SolanaM.require (← AccountView.isExecutable system) Err.incorrectProgramId
  requireKeyEq (AccountView.ownerPtr recipient) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen recipient) == 0) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isExecutable recipient)) Err.invalidAccountData
  requireKeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← AccountView.isExecutable vault)) Err.invalidAccountData

theorem system_run (s : SvmState) (system : Ptr) :
    requireSystemProgram system s =
      if SourceAllocationSystem.keyWords s system = 0 then .ok () s
      else .err Err.incorrectProgramId s := by
  simp only [requireSystemProgram,loadU64,rawLoadU64,Bind.bind,SolanaM.bind,UInt64.add_zero]
  change (SolanaM.require (SourceAllocationSystem.keyWords s system == 0) Err.incorrectProgramId) s = _
  simp only [SolanaM.require,beq_iff_eq]
  split <;> rfl

theorem source_run (s : SvmState) (vault recipient system : Ptr) :
    checks vault recipient system s =
      if SourceAllocationSystem.keyWords s system ≠ 0 then .err Err.incorrectProgramId s
      else if s.mem (system + 3) = 0 then .err Err.incorrectProgramId s
      else if readPubkey s (recipient + 40) ≠ readPubkey s (system + 8) then .err Err.illegalOwner s
      else if s.readU64 (recipient + 80) ≠ 0 then .err Err.invalidAccountData s
      else if s.mem (recipient + 3) ≠ 0 then .err Err.invalidAccountData s
      else if readPubkey s (vault + 40) ≠ readPubkey s (system + 8) then .err Err.illegalOwner s
      else if s.readU64 (vault + 80) ≠ 0 then .err Err.accountAlreadyInitialized s
      else if s.mem (vault + 3) ≠ 0 then .err Err.invalidAccountData s
      else .ok () s := by
  simp only [checks,Bind.bind,Pure.pure,SolanaM.pure,SolanaM.bind,system_run,AccountView.isExecutable,
    rawLoadU8,AccountView.ownerPtr,AccountView.keyPtr,AccountView.dataLen,rawLoadU64,
    ABI.accOwnerOffset,ABI.accKeyOffset,ABI.accDataLenOffset,ABI.accIsExecutableOffset,
    SolanaM.require,SvmState.readU8,SourceInstructionsMetaModel.key_run]
  by_cases a : SourceAllocationSystem.keyWords s system = 0 <;> simp_all []
  by_cases b : s.mem (system + 3) = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases c : readPubkey s (recipient + 40) = readPubkey s (system + 8) <;> simp_all []
  by_cases d : s.readU64 (recipient + 80) = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases e : s.mem (recipient + 3) = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases f : readPubkey s (vault + 40) = readPubkey s (system + 8) <;> simp_all []
  by_cases g : s.readU64 (vault + 80) = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]

  by_cases h : s.mem (vault + 3) = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]

/-- Authoritative continuation after the read-only account admission checks. -/
def afterAccounts (buffer : Ptr) (vault recipient multisig keyA keyB keyC system : AccountView)
    (ix programId : Ptr) : SolanaM Unit := do
  let reserve ← vaultReserveAt buffer
  let funding ← AccountView.lamports vault
  SolanaM.require (funding >= reserve && funding > 0) Err.insufficientFunds
  Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff) multisig recipient (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (← loadU8 ix 1)
  initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId

theorem tail_decomposition (buffer : Ptr)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView) (ix programId : Ptr) :
    SourceCreationModel.tail buffer vault recipient multisig keyA keyB keyC system instructions ix programId =
      (do
        requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
          (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId
        checks vault recipient system
        afterAccounts buffer vault recipient multisig keyA keyB keyC system ix programId) := by
  simp only [SourceCreationModel.tail,checks,afterAccounts,bind_assoc]

end VaultV1.Proofs.SourceCreationAccountModel
