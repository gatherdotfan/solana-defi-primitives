import VaultV1.Proofs.SourceCreationModel
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsModel

/-- Actual sysvar-key guard, with first-error ordering and unchanged state. -/
theorem sysvar_run (s : SvmState) (account : AccountView) :
    requireInstructionsSysvar account s =
      if s.mem account = ABI.nonDupMarker then
        if s.readU64 (account + 8) = 0x66d17b1817d5a706 then
          if s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35 then
            if s.readU64 (account + 8 + 16) = 0xa57556218fc624c1 then
              if s.readU64 (account + 8 + 24) = 0x000000085fcbbadb then .ok () s
              else .err Err.invalidArgument s
            else .err Err.invalidArgument s
          else .err Err.invalidArgument s
        else .err Err.invalidArgument s
      else .err Err.invalidAccountData s := by
  simp [requireInstructionsSysvar, requireNonDup, AccountView.requireNonDup,
    rawLoadU8, loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
    AccountView.keyPtr, ABI.accKeyOffset, SvmState.readU8]
  by_cases marker : s.mem account = ABI.nonDupMarker <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases a : s.readU64 (account + 8) = 0x66d17b1817d5a706 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases c : s.readU64 (account + 8 + 16) = 0xa57556218fc624c1 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases d : s.readU64 (account + 8 + 24) = 0x000000085fcbbadb <;> simp_all [SolanaM.pure,SolanaM.fail]

/-- The real Instructions parser after address authentication. -/
def dataChecks (instructions : AccountView) (keyA keyB keyC programId : Ptr) : SolanaM Unit := do
  let length ← AccountView.dataLen instructions
  SolanaM.require (length >= 4) Err.invalidAccountData
  let data := AccountView.dataPtr instructions
  let payloadLength := length - 2
  let count := (← loadU16 data 0).toUInt64
  let current := (← loadU16 data payloadLength).toUInt64
  SolanaM.require (current < count) Err.invalidAccountData
  let tableEnd := 2 + 2 * count
  SolanaM.require (tableEnd <= payloadLength) Err.invalidAccountData
  let offset := (← loadU16 data (2 + 2 * current)).toUInt64
  SolanaM.require (offset >= tableEnd && offset + 2 <= payloadLength) Err.invalidAccountData
  let accountCount := (← loadU16 data offset).toUInt64
  SolanaM.require (accountCount == 8) Err.invalidAccountData
  let metasStart := offset + 2
  let metasEnd := metasStart + 264
  SolanaM.require (metasEnd + 34 <= payloadLength) Err.invalidAccountData
  requireKeyEq (data + metasEnd) programId Err.invalidArgument
  requireTransactionSigner (data + metasStart + 99) keyA
  requireTransactionSigner (data + metasStart + 132) keyB
  requireTransactionSigner (data + metasStart + 165) keyC

theorem transaction_decomposition (instructions : AccountView) (keyA keyB keyC programId : Ptr) :
    requireThreeTransactionSigners instructions keyA keyB keyC programId =
      (do
        requireInstructionsSysvar instructions
        dataChecks instructions keyA keyB keyC programId) := rfl

end VaultV1.Proofs.SourceInstructionsModel
