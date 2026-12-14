import VaultV1.Proofs.Withdrawal
import LeanSVM.Verify.Layout

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.Dispatch

/-! Exact entrypoint dispatch over valid runtime serialization. This connects
handler proofs to the sole public program entrypoint; it does not certify
machine lowering or supply external account/signature authenticity. -/

/-- The entrypoint's preliminary parser returns exactly the serialized instruction. -/
theorem parse0_exact {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen) :
    Input.parse0 input s =
      .ok ({ ptr := afterAccsPtr input specs + 8, len := ixLen },
        afterAccsPtr input specs + 8 + ixLen) s := by
  have first : accPtr input specs 0 = Input.firstAccount input := by
    cases specs
    all_goals simp [accPtr, accOffsetNat, Input.firstAccount]
  have skip : Input.skipAccounts (Input.firstAccount input) (UInt64.ofNat specs.length) s =
      .ok (afterAccsPtr input specs) s := by
    simpa [first] using layout.skipAccounts_valid 0 (Nat.zero_le _)
  simp [Input.parse0, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure,
    SolanaM.bind, SolanaM.pure, layout.numAccsEq, skip, layout.ixLenEq]

/-- Complete operational behavior: empty and unknown opcodes fail; only 0 and 1 dispatch. -/
theorem run_eq {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen) :
    entrypoint input s =
      if ixLen >= 1 then
        if s.readU8 (afterAccsPtr input specs + 8) = 0 then createVault input s
        else if s.readU8 (afterAccsPtr input specs + 8) = 1 then withdraw input s
        else .err Err.invalidInstructionData (Withdrawal.workspaceState s)
      else .err Err.invalidInstructionData (Withdrawal.workspaceState s) := by
  have layout' := Withdrawal.workspace_layout layout
  by_cases length : ixLen >= 1
  all_goals by_cases zero : s.readU8 (afterAccsPtr input specs + 8) = 0
  all_goals by_cases one : s.readU8 (afterAccsPtr input specs + 8) = 1
  all_goals by_cases validOp : s.readU8 (afterAccsPtr input specs + 8) <= 1
  all_goals simp only [SvmState.readU8] at zero one validOp
  all_goals
    simp [entrypoint, createVault, withdraw, stackAlloc, rawStackAlloc, workspaceSize,
      parse0_exact layout', Withdrawal.workspaceState, Withdrawal.workspacePointer,
      Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      loadU8, rawLoadU8, SvmState.readU8, length, zero, one, validOp]
  all_goals simp_all [SvmState.readU8]

/-- Every public-entrypoint success is exactly a successful named handler. -/
theorem success_iff {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen) :
    entrypoint input s = .ok () t ↔ ixLen >= 1 ∧
      ((s.readU8 (afterAccsPtr input specs + 8) = 0 ∧ createVault input s = .ok () t) ∨
        (s.readU8 (afterAccsPtr input specs + 8) = 1 ∧ withdraw input s = .ok () t)) := by
  rw [run_eq layout]
  by_cases length : ixLen >= 1
  all_goals by_cases zero : s.readU8 (afterAccsPtr input specs + 8) = 0
  all_goals by_cases one : s.readU8 (afterAccsPtr input specs + 8) = 1
  all_goals simp_all

/-- Empty instruction data changes only the internal allocation cursor. -/
theorem rejects_empty {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    (layout : ValidSerializedInput s input specs 0) :
    entrypoint input s = .err Err.invalidInstructionData (Withdrawal.workspaceState s) := by
  simp [run_eq layout]

/-- Unknown opcodes preserve all memory and metadata except the internal allocation cursor. -/
theorem rejects_unknown {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (notCreate : s.readU8 (afterAccsPtr input specs + 8) ≠ 0)
    (notWithdraw : s.readU8 (afterAccsPtr input specs + 8) ≠ 1) :
    entrypoint input s = .err Err.invalidInstructionData (Withdrawal.workspaceState s) := by
  simp [run_eq layout, notCreate, notWithdraw]

/-- Exact composition point for creation safety, liveness, and rejection proofs. -/
theorem creation {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    (layout : ValidSerializedInput s input specs 2)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0) :
    entrypoint input s = createVault input s := by
  simp [run_eq layout, opcode]

/-- Exact composition point for withdrawal safety, liveness, and rejection proofs. -/
theorem withdrawal {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    (layout : ValidSerializedInput s input specs 9)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1) :
    entrypoint input s = withdraw input s := by
  simp [run_eq layout, opcode]

end VaultV1.Proofs.Dispatch
