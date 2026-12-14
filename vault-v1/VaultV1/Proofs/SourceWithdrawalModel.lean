import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceWithdrawalModel

/-- Actual parser/dispatcher normalization for a correctly sized withdrawal.
Duplicate-account rejection is retained: validation repeats precisely the same
three marker checks, so no successful parse or authorization is assumed. -/
theorem through_validation (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1) :
    entrypoint input s =
      (do
        validateWithdrawal (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2)
          (afterAccsPtr input specs + 8 + 9)
        let reserve ← vaultReserveAt (Withdrawal.workspacePointer s)
        let amount ← loadU64 (afterAccsPtr input specs + 8) 1
        transferWithReserve (accPtr input specs 1) (accPtr input specs 2) amount reserve)
        (Withdrawal.workspaceState s) := by
  have prepared := Withdrawal.workspace_layout layout
  have countW : (Withdrawal.workspaceState s).readU64 input = 3 := by
    change s.readU64 input = 3
    rw [layout.numAccsEq, count]
    rfl
  have opByte : s.mem (afterAccsPtr input specs + 8) = 1 := opcode
  rw [Dispatch.withdrawal layout opcode, Withdrawal.run_eq]
  by_cases a : s.mem (accPtr input specs 0) = ABI.nonDupMarker
  all_goals by_cases v : s.mem (accPtr input specs 1) = ABI.nonDupMarker
  all_goals by_cases r : s.mem (accPtr input specs 2) = ABI.nonDupMarker
  all_goals simp [withdrawAt, Input.numAccounts, rawLoadU64, countW, Input.parseStrict3,
    prepared.parse3_valid (by omega), Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.fail, AccountView.requireNonDup, validateWithdrawal, requireNonDup,
    rawLoadU8, loadU8, a, v, r, opByte, SvmState.readU8]

/-- A real validation rejection is the public program's exact error and state. -/
theorem validation_error (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (code : UInt64)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (rejected : validateWithdrawal (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2)
      (afterAccsPtr input specs + 8 + 9) (Withdrawal.workspaceState s) =
        .err code (Withdrawal.workspaceState s)) :
    entrypoint input s = .err code (Withdrawal.workspaceState s) := by
  rw [through_validation s input specs layout count opcode]
  simp only [Bind.bind, SolanaM.bind, rejected]

end VaultV1.Proofs.SourceWithdrawalModel
