import VaultV1.Create
import VaultV1.Withdraw

open LeanSVM

namespace VaultV1

@[inline] def withdrawAt (buffer input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts input) == 3) Err.notEnoughAccountKeys
  let (authority, vault, recipient, ix, programId) ← Input.parseStrict3 input
  SolanaM.require (ix.len == 9) Err.invalidInstructionData
  SolanaM.require ((← loadU8 ix.ptr 0) == 1) Err.invalidInstructionData
  validateWithdrawal authority vault recipient programId
  let reserve ← vaultReserveAt buffer
  transferWithReserve vault recipient (← loadU64 ix.ptr 1) reserve

/-- Standalone withdrawal uses the same workspace and body as public dispatch. -/
@[inline] def withdraw (input : Ptr) : SolanaM Unit := do
  let buffer ← stackAlloc workspaceSize
  withdrawAt buffer input

/-- Complete two-opcode dispatch. No configuration, close, delegation, recovery,
arbitrary invocation, or protocol fee instruction exists. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let buffer ← stackAlloc workspaceSize
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  SolanaM.require (op <= 1) Err.invalidInstructionData
  if op == 0 then createVaultAt buffer input
  else if op == 1 then withdrawAt buffer input
  else SolanaM.fail Err.invalidInstructionData

end VaultV1
