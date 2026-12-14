import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationLength

/-- Wrong creation instruction lengths preserve parser error order: the first
duplicate slot rejects; otherwise the explicit two-byte length guard rejects. -/
theorem rejected_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput s input specs ixLen) (length : (1 : UInt64) ≤ ixLen)
    (count : specs.length = 8) (wrongLength : ixLen ≠ 2)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  have num : s.readU64 input = 8 := layout.numAccsEq.trans (by rw [count]; rfl)
  have numW : (Withdrawal.workspaceState s).readU64 input = 8 := num
  have created : createVault input s =
      createVaultAt (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s) := rfl
  have prepared := Withdrawal.workspace_layout layout
  have cursor := SourceLayout.instruction_cursor layout
  simp only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes, num] at cursor
  have next0 : SourceHelpers.nextCursorValue s.mem (input + 8) = accPtr input specs 1 := by
    simpa only [SourceLayout.first_account] using SourceLayout.next_cursor layout (by omega : 0 < specs.length)
  have next1 := SourceLayout.next_cursor layout (by omega : 1 < specs.length)
  have next2 := SourceLayout.next_cursor layout (by omega : 2 < specs.length)
  have next3 := SourceLayout.next_cursor layout (by omega : 3 < specs.length)
  have next4 := SourceLayout.next_cursor layout (by omega : 4 < specs.length)
  have next5 := SourceLayout.next_cursor layout (by omega : 5 < specs.length)
  have next6 := SourceLayout.next_cursor layout (by omega : 6 < specs.length)
  have next7 := SourceLayout.next_cursor layout (by omega : 7 < specs.length)
  have end8 : accPtr input specs 8 = afterAccsPtr input specs := by
    change accPtr input specs 8 = accPtr input specs specs.length
    rw [count]
  simp only [SvmState.readU8] at opcode
  by_cases a0 : s.mem (accPtr input specs 0) = ABI.nonDupMarker
  · by_cases a1 : s.mem (accPtr input specs 1) = ABI.nonDupMarker
    · by_cases a2 : s.mem (accPtr input specs 2) = ABI.nonDupMarker
      · by_cases a3 : s.mem (accPtr input specs 3) = ABI.nonDupMarker
        · by_cases a4 : s.mem (accPtr input specs 4) = ABI.nonDupMarker
          · by_cases a5 : s.mem (accPtr input specs 5) = ABI.nonDupMarker
            · by_cases a6 : s.mem (accPtr input specs 6) = ABI.nonDupMarker
              · by_cases a7 : s.mem (accPtr input specs 7) = ABI.nonDupMarker
                · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
                  simp only [SvmState.readU8, length, opcode, ↓reduceIte]
                  rw [created]
                  simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
                    prepared.parse8_valid (by omega), Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
                    a0, a1, a2, a3, a4, a5, a6, a7, SvmState.readU8, wrongLength]
                  simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5 a6 a7
                  repeat' first
                    | exact .refl _
                    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
                    | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                        ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                        SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                        next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                        layout.ixLenEq, opcode, length, wrongLength, a0, a1, a2, a3, a4, a5, a6, a7, boolW, beq_iff_eq]
                · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
                  simp only [SvmState.readU8, length, opcode, ↓reduceIte]
                  rw [created]
                  simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
                    prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
                    a0, a1, a2, a3, a4, a5, a6, a7, SvmState.readU8]
                  simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5 a6 a7
                  repeat' first
                    | exact .refl _
                    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
                    | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                        ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                        SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                        next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                        layout.ixLenEq, opcode, length, a0, a1, a2, a3, a4, a5, a6, a7, boolW, beq_iff_eq, UInt8.toUInt64_inj]
              · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
                simp only [SvmState.readU8, length, opcode, ↓reduceIte]
                rw [created]
                simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
                  prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
                  SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
                  a0, a1, a2, a3, a4, a5, a6, SvmState.readU8]
                simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5 a6
                repeat' first
                  | exact .refl _
                  | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
                  | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                      ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                      SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                      next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                      layout.ixLenEq, opcode, length, a0, a1, a2, a3, a4, a5, a6, boolW, beq_iff_eq, UInt8.toUInt64_inj]
            · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
              simp only [SvmState.readU8, length, opcode, ↓reduceIte]
              rw [created]
              simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
                prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
                SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
                a0, a1, a2, a3, a4, a5, SvmState.readU8]
              simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5
              repeat' first
                | exact .refl _
                | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
                | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                    ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                    SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                    next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                    layout.ixLenEq, opcode, length, a0, a1, a2, a3, a4, a5, boolW, beq_iff_eq, UInt8.toUInt64_inj]
          · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
            simp only [SvmState.readU8, length, opcode, ↓reduceIte]
            rw [created]
            simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
              prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
              SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
              a0, a1, a2, a3, a4, SvmState.readU8]
            simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4
            repeat' first
              | exact .refl _
              | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
              | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                  ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                  SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                  next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                  layout.ixLenEq, opcode, length, a0, a1, a2, a3, a4, boolW, beq_iff_eq, UInt8.toUInt64_inj]
        · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
          simp only [SvmState.readU8, length, opcode, ↓reduceIte]
          rw [created]
          simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
            prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
            SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
            a0, a1, a2, a3, SvmState.readU8]
          simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3
          repeat' first
            | exact .refl _
            | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
            | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
                ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
                SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
                next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
                layout.ixLenEq, opcode, length, a0, a1, a2, a3, boolW, beq_iff_eq, UInt8.toUInt64_inj]
      · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
        simp only [SvmState.readU8, length, opcode, ↓reduceIte]
        rw [created]
        simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
          prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
          SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
          a0, a1, a2, SvmState.readU8]
        simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2
        repeat' first
          | exact .refl _
          | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
          | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
              ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
              SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
              next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
              layout.ixLenEq, opcode, length, a0, a1, a2, boolW, beq_iff_eq, UInt8.toUInt64_inj]
    · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
      simp only [SvmState.readU8, length, opcode, ↓reduceIte]
      rw [created]
      simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
        prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
        SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
        a0, a1, SvmState.readU8]
      simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1
      repeat' first
        | exact .refl _
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
            ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
            SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
            next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
            layout.ixLenEq, opcode, length, a0, a1, boolW, beq_iff_eq, UInt8.toUInt64_inj]
  · simp only [SolanaM.runEntry, Dispatch.run_eq layout]
    simp only [SvmState.readU8, length, opcode, ↓reduceIte]
    rw [created]
    simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Input.parseStrict8,
      prepared.parse8_valid (by omega), Bind.bind, SolanaM.bind, SolanaM.pure,
      SolanaM.require, SolanaM.fail, AccountView.requireNonDup, rawLoadU8,
      a0, SvmState.readU8]
    simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
          ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
          SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
          next0, next1, next2, next3, next4, next5, next6, next7, end8, cursor,
          layout.ixLenEq, opcode, length, a0, boolW, beq_iff_eq, UInt8.toUInt64_inj]

end VaultV1.Proofs.SourceCreationLength
