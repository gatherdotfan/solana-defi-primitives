import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceWithdrawalLength

/-- Wrong withdrawal instruction lengths preserve the actual parser error order:
duplicate records fail first; otherwise the explicit length guard rejects. -/
theorem rejected_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput s input specs ixLen) (length : (1 : UInt64) ≤ ixLen)
    (count : specs.length = 3) (wrongLength : ixLen ≠ 9)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  have num : s.readU64 input = 3 := layout.numAccsEq.trans (by rw [count]; rfl)
  have numW : (Withdrawal.workspaceState s).readU64 input = 3 := num
  have prepared := Withdrawal.workspace_layout layout
  have cursor := SourceLayout.instruction_cursor layout
  simp only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes, num] at cursor
  have next0 : SourceHelpers.nextCursorValue s.mem (input + 8) = accPtr input specs 1 := by
    simpa only [SourceLayout.first_account] using SourceLayout.next_cursor layout (by omega : 0 < specs.length)
  have next1 := SourceLayout.next_cursor layout (by omega : 1 < specs.length)
  have next2 := SourceLayout.next_cursor layout (by omega : 2 < specs.length)
  have end3 : accPtr input specs 3 = afterAccsPtr input specs := by
    change accPtr input specs 3 = accPtr input specs specs.length
    rw [count]
  simp only [SvmState.readU8] at opcode
  by_cases a : s.mem (accPtr input specs 0) = ABI.nonDupMarker
  all_goals by_cases v : s.mem (accPtr input specs 1) = ABI.nonDupMarker
  all_goals by_cases r : s.mem (accPtr input specs 2) = ABI.nonDupMarker
  all_goals
    simp only [SolanaM.runEntry, Dispatch.run_eq layout]
    simp only [SvmState.readU8, length, opcode, ↓reduceIte]
    rw [Withdrawal.run_eq]
    simp [withdrawAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict3,
      prepared.parse3_valid (by omega), Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
      SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
      a, v, r, SvmState.readU8, wrongLength]
    simp only [SourceLayout.first_account, ABI.nonDupMarker] at a v r
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
          ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
          SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
          next0, next1, next2, end3, cursor, layout.ixLenEq, opcode, length, wrongLength,
          a, v, r, boolW, beq_iff_eq, UInt8.toUInt64_inj]

end VaultV1.Proofs.SourceWithdrawalLength
