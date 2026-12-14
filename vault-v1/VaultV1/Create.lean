import VaultV1.Layout
import VaultV1.Rent
import VaultV1.Squads
import VaultV1.TransactionSigners
import LeanSVM.Token2022

open LeanSVM LeanSVM.CPI LeanSVM.Token2022

namespace VaultV1

/-- Same complete System-ID check as the SDK, inline to avoid private result slots. -/
@[inline] def requireSystemProgram (system : AccountView) : SolanaM Unit := do
  let key := AccountView.keyPtr system
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) Err.incorrectProgramId

theorem requireSystemProgram_eq : requireSystemProgram = CPI.checkSystemProg := rfl

/-- Allocation-free System CPI marshalling. The caller supplies 168 bytes of
scratch, reused only after each synchronous CPI returns. -/
@[inline] def allocateVault (system vault seeds buffer : Ptr) : SolanaM Unit := do
  requireSystemProgram system
  let data := buffer + 112
  let signer := buffer + 152
  writeSignerGroup signer seeds 3
  storeU32 data 0 8
  storeU64 data 4 stateSize
  writeMeta (buffer + 40) vault 1 1
  writeAccountInfo (buffer + 56) vault
  writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 data 12
  let rc ← sysInvokeSignedC buffer (buffer + 56) 1 signer 1
  SolanaM.require (rc == 0) rc

@[inline] def assignVault (system vault programId seeds buffer : Ptr) : SolanaM Unit := do
  requireSystemProgram system
  let data := buffer + 112
  let signer := buffer + 152
  writeSignerGroup signer seeds 3
  storeU32 data 0 1
  pubkeyCopy (data + 4) programId
  writeMeta (buffer + 40) vault 1 1
  writeAccountInfo (buffer + 56) vault
  writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 data 36
  let rc ← sysInvokeSignedC buffer (buffer + 56) 1 signer 1
  SolanaM.require (rc == 0) rc

/-- Create the sole canonical Vault for this recipient. Funding is a native
System transfer, possibly earlier in the same transaction. Prefunding does not
block creation or convey authority. Only pinned System Allocate/Assign CPIs run.
The namespace is the fixed eight bytes `vault-v1`; no user nonce is accepted. -/
@[inline] def initializeVaultAt (buf : Ptr)
    (vault recipient keyA keyB keyC system : AccountView) (programId : Ptr) : SolanaM Unit := do
  let seeds := buf + 8
  let derived := buf + 56
  let bump := buf + 88
  storeU64 buf 0 0x31762d746c756176
  storeU64 seeds 0 buf
  storeU64 seeds 8 8
  storeU64 seeds 16 (AccountView.keyPtr recipient)
  storeU64 seeds 24 32
  let rc ← tryFindProgramAddress seeds 2 programId derived bump
  SolanaM.require (rc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr vault) derived Err.invalidSeeds
  storeU64 seeds 32 bump
  storeU64 seeds 40 1
  allocateVault system vault seeds (buf + 96)
  assignVault system vault programId seeds (buf + 96)
  requireKeyEq (AccountView.ownerPtr vault) programId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == stateSize) Err.invalidAccountData
  let data := AccountView.dataPtr vault
  zeroWords data 0 18
  pubkeyCopy (data + keyAOff) (AccountView.keyPtr keyA)
  pubkeyCopy (data + keyBOff) (AccountView.keyPtr keyB)
  pubkeyCopy (data + keyCOff) (AccountView.keyPtr keyC)
  pubkeyCopy (data + ownerOff) (AccountView.keyPtr recipient)
  storeU8 data bumpOff (← loadU8 bump)
  storeU64 data 0 magic

/-- Standalone initialization wrapper sharing the authoritative buffer-taking body. -/
@[noinline] def initializeVault
    (vault recipient keyA keyB keyC system : AccountView) (programId : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 264
  initializeVaultAt buf vault recipient keyA keyB keyC system programId

/-- Exactly eight accounts, in the order documented by the client ABI. The
three key accounts follow Squads' stored member order. Recipient need not sign. -/
@[inline] def createVaultAt (buffer input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts input) == 8) Err.notEnoughAccountKeys
  let (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) ←
    Input.parseStrict8 input
  SolanaM.require (ix.len == 2) Err.invalidInstructionData
  SolanaM.require ((← loadU8 ix.ptr 0) == 0) Err.invalidInstructionData
  requireWritable vault
  requireSigner keyA
  requireSigner keyB
  requireSigner keyC
  requireKeyNe (AccountView.keyPtr keyA) (AccountView.keyPtr keyB)
  requireKeyNe (AccountView.keyPtr keyA) (AccountView.keyPtr keyC)
  requireKeyNe (AccountView.keyPtr keyB) (AccountView.keyPtr keyC)
  requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId
  requireSystemProgram system
  SolanaM.require (← AccountView.isExecutable system) Err.incorrectProgramId
  requireKeyEq (AccountView.ownerPtr recipient) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen recipient) == 0) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isExecutable recipient)) Err.invalidAccountData
  -- A program-owned initialized account can never enter this path again.
  requireKeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← AccountView.isExecutable vault)) Err.invalidAccountData
  let reserve ← vaultReserveAt buffer
  let funding ← AccountView.lamports vault
  SolanaM.require (funding >= reserve && funding > 0) Err.insufficientFunds
  Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff) multisig recipient (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (← loadU8 ix.ptr 1)
  initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId

/-- Standalone creation uses the same workspace and body as public dispatch. -/
@[inline] def createVault (input : Ptr) : SolanaM Unit := do
  let buffer ← stackAlloc workspaceSize
  createVaultAt buffer input

end VaultV1
