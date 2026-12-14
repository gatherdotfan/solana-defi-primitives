import VaultV1.Proofs.SourceWithdrawal
import VaultV1.Proofs.SourceTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs

namespace VaultV1.Proofs.SourceWithdrawalOutcomes

/-- Actual public-entrypoint correspondence for every transfer outcome after
valid withdrawal authorization and supported current Rent. Exact debit requests
may succeed, exceed the balance/reserve, or overflow the recipient; no balance
inequality, source success, or halting premise is assumed. -/
theorem authorized_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions s (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9))
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  obtain ⟨bufferNonzero, bufferLow, bufferAligned⟩ := Withdrawal.workspace_geometry s room low aligned
  have bufferStack : (Withdrawal.workspacePointer s).toNat < ACC_MEM_LO.toNat := by omega
  have originalPolicy := policy
  have originalOpcode := opcode
  have skip : SourceHelpers.skipValue s.mem (s.readU64 input).toNat (input + 8) = afterAccsPtr input specs := by
    simpa only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes] using
      SourceLayout.instruction_cursor layout
  have num : s.readU64 input = 3 := layout.numAccsEq.trans (by rw [count]; rfl)
  rw [num] at skip
  have next0 : SourceHelpers.nextCursorValue s.mem (input + 8) = accPtr input specs 1 := by
    simpa only [SourceLayout.first_account] using SourceLayout.next_cursor layout (by omega : 0 < specs.length)
  have next1 := SourceLayout.next_cursor layout (by omega : 1 < specs.length)
  have next2 := SourceLayout.next_cursor layout (by omega : 2 < specs.length)
  have end3 : accPtr input specs 3 = afterAccsPtr input specs := by
    change accPtr input specs 3 = accPtr input specs specs.length
    rw [count]
  rcases policy with ⟨dupA, dupV, dupR, signer, writableV, writableR, owner,
    nonexec, size, magic, nonalias, recipient, keys⟩
  simp only [SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset,
    ABI.accIsWritableOffset, ABI.accIsExecutableOffset, ABI.accDataLenOffset,
    AccountView.ownerPtr, AccountView.dataPtr, AccountView.keyPtr] at dupA dupV dupR signer writableV writableR owner nonexec size magic nonalias recipient keys
  have ownerValue := SourcePubkeyEq.result_of_equal s _ _ owner
  have recipientValue := SourcePubkeyEq.result_of_equal s _ _ recipient
  have nonaliasValue := SourcePubkeyEq.result_of_ne s _ _ nonalias
  simp only [SvmState.readU8] at opcode signer writableV writableR nonexec
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) nonaliasValue _ _)) ?_
    | simp only [Input.ofSvmState, SourceHelpers.word_mask,
        ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes,
        SourceHelpers.byte_mask, SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero,
        SvmState.readU8, num,
        next0, next1, next2, end3, skip, layout.ixLenEq, opcode, dupA, dupV, dupR, boolW, beq_iff_eq, UInt8.toUInt64_inj,
        signer, writableV, writableR, nonexec, size, magic, ownerValue, recipientValue]
  withdrawal_split_join 159
  · by_cases keyA : readPubkey s (accPtr input specs 1 + 88 + 8) = readPubkey s (input + 8 + 8)
    · have keyValue := SourcePubkeyEq.result_of_equal s _ _ keyA
      simp only [keyValue]
      source_steps
    · have keyValue := SourcePubkeyEq.result_of_ne s _ _ keyA
      refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) keyValue _ _)) ?_
      source_steps
      by_cases keyB : readPubkey s (accPtr input specs 1 + 88 + 40) = readPubkey s (input + 8 + 8)
      · have keyBValue := SourcePubkeyEq.result_of_equal s _ _ keyB
        simp only [keyBValue]
        source_steps
      · have keyBValue := SourcePubkeyEq.result_of_ne s _ _ keyB
        refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) keyBValue _ _)) ?_
        source_steps
        have keyC : readPubkey s (accPtr input specs 1 + 88 + 72) = readPubkey s (input + 8 + 8) := by
          rcases keys with a | b | c
          · exact False.elim (keyA a)
          · exact False.elim (keyB b)
          · exact c
        have keyCValue := SourcePubkeyEq.result_of_equal s _ _ keyC
        simp only [keyCValue]
        source_steps
  · refine SourceReserve.compose (Withdrawal.workspaceState s) (Withdrawal.workspacePointer s)
      (Withdrawal.workspacePointer s) _ ⟨_, _⟩ _ [] _
      (by simp only [↓SourceReserve.lookup_bind, ↓SourceReserve.lookup_jp, ↓reduceIte]; simp [Withdrawal.workspacePointer, workspaceSize])
      (by simp only [↓SourceReserve.lookup_bind, ↓SourceReserve.lookup_jp, ↓reduceIte]; rfl)
      (by simp only [MonoEnv.findJp]; rfl)
      bufferNonzero bufferStack bufferAligned supported ?_
    intro raw u rawRun
    have rentRun : vaultReserveAt (Withdrawal.workspacePointer s) (Withdrawal.workspaceState s) =
        .ok (retainedReserve raw) u := by
      simp [vaultReserveAt, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawRun]
    have prepared := Withdrawal.workspace_layout layout
    have parsed : Input.parseStrict3 input Err.invalidAccountData (Withdrawal.workspaceState s) =
        .ok (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2,
          {ptr := afterAccsPtr input specs + 8, len := 9}, afterAccsPtr input specs + 8 + 9)
          (Withdrawal.workspaceState s) := by
      have ma := originalPolicy.1
      have mv := originalPolicy.2.1
      have mr := originalPolicy.2.2.1
      simp [Input.parseStrict3, Bind.bind, SolanaM.bind, prepared.parse3_valid (by omega),
        AccountView.requireNonDup, rawLoadU8, SvmState.readU8, ma, mv, mr, SolanaM.require, SolanaM.pure]
    have validate := WithdrawalValidation.succeeds _ _ _ _ (Withdrawal.workspaceState s) originalPolicy
    have numW : (Withdrawal.workspaceState s).readU64 input = 3 := num
    have opcodeW : (Withdrawal.workspaceState s).readU8 (afterAccsPtr input specs + 8) = 1 := originalOpcode
    have whole : entrypoint input s = transferWithReserve (accPtr input specs 1) (accPtr input specs 2)
        (u.readU64 (afterAccsPtr input specs + 8 + 1)) (retainedReserve raw) u := by
      rw [Dispatch.withdrawal layout originalOpcode, Withdrawal.run_eq]
      simp [withdrawAt, Input.numAccounts, rawLoadU64, loadU8, rawLoadU8, numW, parsed,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, opcodeW, validate, rentRun, loadU64]
    simp only [SolanaM.runEntry, whole]
    exact SourceTransfer.all_outcomes u (Withdrawal.workspacePointer s) (afterAccsPtr input specs + 8)
      (accPtr input specs 1) (accPtr input specs 2) raw _
      (by simp only [↓SourceReserve.lookup_bind, ↓reduceIte]; rfl)
      (by simp only [↓SourceReserve.lookup_bind, ↓reduceIte]; rfl)
      (by simp only [↓SourceReserve.lookup_bind, ↓reduceIte]; rfl)
      (by simp only [↓SourceReserve.lookup_bind, ↓reduceIte]; rfl)
      (by rfl) (by rfl)

/-- Complete normal-result correspondence for authorized withdrawals under a
supported Rent policy, for any compiler observation parameters. -/
theorem authorized (x : Input) (s : SvmState) (specs : List SerializedAccSpec)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr x.ptr specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions s (accPtr x.ptr specs 0) (accPtr x.ptr specs 1)
      (accPtr x.ptr specs 2) (afterAccsPtr x.ptr specs + 8 + 9))
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  refine ⟨⟨(SolanaM.runEntry (entrypoint x.ptr) s).1,
    (SolanaM.runEntry (entrypoint x.ptr) s).2.mem,
    (SolanaM.runEntry (entrypoint x.ptr) s).2.toMeta⟩,
    ?_, EntrypointSemantics.OutputRep.of_exact rfl rfl rfl⟩
  unfold MonoHalts
  rw [SourceWithdrawal.initial_of_rep _ x s represented]
  exact authorized_with_layout s x.ptr specs layout count opcode policy room low aligned supported

end VaultV1.Proofs.SourceWithdrawalOutcomes
