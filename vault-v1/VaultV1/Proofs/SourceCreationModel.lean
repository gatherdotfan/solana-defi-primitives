import VaultV1.Proofs.SourceCreationParser
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationModel

/-- The actual first policy checks, factored without changing source behavior. -/
def front (vault keyA keyB keyC : AccountView) : SolanaM Unit := do
  requireWritable vault
  requireSigner keyA
  requireSigner keyB
  requireSigner keyC
  requireKeyNe (AccountView.keyPtr keyA) (AccountView.keyPtr keyB)
  requireKeyNe (AccountView.keyPtr keyA) (AccountView.keyPtr keyC)
  requireKeyNe (AccountView.keyPtr keyB) (AccountView.keyPtr keyC)

/-- Exact remaining authoritative creation body after the first policy checks. -/
def tail (buffer : Ptr) (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix programId : Ptr) : SolanaM Unit := do
  requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId
  requireSystemProgram system
  SolanaM.require (← AccountView.isExecutable system) Err.incorrectProgramId
  requireKeyEq (AccountView.ownerPtr recipient) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen recipient) == 0) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isExecutable recipient)) Err.invalidAccountData
  requireKeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr system) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← AccountView.isExecutable vault)) Err.invalidAccountData
  let reserve ← vaultReserveAt buffer
  let funding ← AccountView.lamports vault
  SolanaM.require (funding >= reserve && funding > 0) Err.insufficientFunds
  Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff) multisig recipient (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (← loadU8 ix 1)
  initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId

def body (buffer : Ptr) (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix programId : Ptr) : SolanaM Unit := do
  front vault keyA keyB keyC
  tail buffer vault recipient multisig keyA keyB keyC system instructions ix programId

/-- Strict parsing and dispatch are derived from original serialized bytes.
This equality covers all subsequent policy, native error and success outcomes. -/
theorem source_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2) (count : specs.length = 8)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
    (nondup : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker) :
    entrypoint input s = body (Withdrawal.workspacePointer s)
      (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2) (accPtr input specs 3)
      (accPtr input specs 4) (accPtr input specs 5) (accPtr input specs 6) (accPtr input specs 7)
      (afterAccsPtr input specs + 8) (afterAccsPtr input specs + 8 + 2) (Withdrawal.workspaceState s) := by
  simp only [body,front,tail,bind_assoc]
  have num : (Withdrawal.workspaceState s).readU64 input = 8 :=
    layout.numAccsEq.trans (by rw [count]; rfl)
  have parsed := Create.creation_parse (Withdrawal.workspaceState s) input specs
    (Withdrawal.workspace_layout layout) count nondup
  rw [Dispatch.creation layout opcode]
  change createVaultAt (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s) = _
  simp only [createVaultAt, Input.numAccounts, rawLoadU64, num, Bind.bind, SolanaM.bind,
    SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure, parsed,
    loadU8, rawLoadU8, UInt64.add_zero]
  have tag : (Withdrawal.workspaceState s).readU8 (afterAccsPtr input specs + 8) = 0 := opcode
  rw [tag]
  simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure]

end VaultV1.Proofs.SourceCreationModel
