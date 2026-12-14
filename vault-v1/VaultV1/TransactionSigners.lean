import LeanSVM.Input

open LeanSVM

namespace VaultV1

/-- Authenticate the runtime-managed Instructions sysvar, never caller data. -/
@[inline] def requireInstructionsSysvar (account : AccountView) : SolanaM Unit := do
  requireNonDup account
  let key := AccountView.keyPtr account
  SolanaM.require ((← loadU64 key 0) == 0x66d17b1817d5a706) Err.invalidArgument
  SolanaM.require ((← loadU64 key 8) == 0xc0c2fd5504d4da35) Err.invalidArgument
  SolanaM.require ((← loadU64 key 16) == 0xa57556218fc624c1) Err.invalidArgument
  SolanaM.require ((← loadU64 key 24) == 0x000000085fcbbadb) Err.invalidArgument

/-- A top-level account meta explicitly requires a regular transaction signature. -/
@[inline] def requireTransactionSigner (descriptor key : Ptr) : SolanaM Unit := do
  SolanaM.require (((← loadU8 descriptor) &&& 1) != 0) Err.missingRequiredSignature
  requireKeyEq (descriptor + 1) key Err.invalidAccountData

/-- Creation is a top-level instruction with eight fixed account positions.
Authenticate its program ID and original-key signer metas in the runtime-managed
Instructions sysvar. CPI-generated PDA signers cannot satisfy this context.
No account scan or caller-selected signer index is used. -/
@[inline] def requireThreeTransactionSigners
    (instructions : AccountView) (keyA keyB keyC programId : Ptr) : SolanaM Unit := do
  requireInstructionsSysvar instructions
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

end VaultV1
