import VaultV1.Layout
import LeanSVM.Input

open LeanSVM

namespace VaultV1

/-- Read-only withdrawal validation. This is the original three-key model:
one registered key authorizes, and the fixed Squads custody PDA receives SOL.
It deliberately never uses the recipient as the withdrawal authority. -/
@[inline] def validateWithdrawal
    (authority vault recipient : AccountView) (programId : Ptr) : SolanaM Unit := do
  requireNonDup authority
  requireNonDup vault
  requireNonDup recipient
  requireSigner authority
  requireWritable vault
  requireWritable recipient
  requireKeyEq (AccountView.ownerPtr vault) programId Err.illegalOwner
  SolanaM.require (!(← AccountView.isExecutable vault)) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen vault) == stateSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault 0) == magic) Err.uninitializedAccount
  requireKeyNe (AccountView.keyPtr vault) (AccountView.keyPtr recipient)
  let state := AccountView.dataPtr vault
  requireKeyEq (state + ownerOff) (AccountView.keyPtr recipient) Err.illegalOwner
  let a ← pubkeyEq (state + keyAOff) (AccountView.keyPtr authority)
  let b ← pubkeyEq (state + keyBOff) (AccountView.keyPtr authority)
  let c ← pubkeyEq (state + keyCOff) (AccountView.keyPtr authority)
  SolanaM.require (a || b || c) Err.missingRequiredSignature

/-- Checked balance operation used by withdrawal. `reserve` is an internally
computed retained reserve, never an instruction argument. The rent adapter and
instruction dispatcher are wired in `Program.lean`; this module alone is
not a deployable program. All checks precede both persistent writes. -/
@[inline] def transferWithReserve
    (vault recipient : AccountView) (amount reserve : UInt64) : SolanaM Unit := do
  let before ← AccountView.lamports vault
  let after ← checkedSub64 before amount Err.insufficientFunds
  SolanaM.require (after >= reserve) Err.insufficientFunds
  SolanaM.require (after > 0) Err.insufficientFunds
  let recipientBefore ← AccountView.lamports recipient
  let recipientAfter ← checkedAdd64 recipientBefore amount
  AccountView.setLamports vault after
  AccountView.setLamports recipient recipientAfter

end VaultV1
