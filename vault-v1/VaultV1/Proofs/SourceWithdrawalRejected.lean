import VaultV1.Proofs.SourceWithdrawalModel
import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceWithdrawalRejected

/-- Every validation rejection follows the same actual extracted branches and
returns exactly the public source error, without a successful-execution premise.
This includes duplicate records, flags, owner/data guards, recipient, and membership. -/
theorem rejected_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (invalid : ¬ WithdrawalValidation.Conditions s (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9)) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  have invalidW : ¬ WithdrawalValidation.Conditions (Withdrawal.workspaceState s)
      (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2)
      (afterAccsPtr input specs + 8 + 9) := invalid
  obtain ⟨code, rejected⟩ : ∃ code, validateWithdrawal (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9) (Withdrawal.workspaceState s) =
        .err code (Withdrawal.workspaceState s) := by
    cases run : validateWithdrawal (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9) (Withdrawal.workspaceState s) with
    | ok value t =>
      cases value
      exact False.elim (invalidW ((WithdrawalValidation.ok_iff ..).mp run).1)
    | err code t =>
      have unchanged := WithdrawalValidation.error_unchanged run
      subst t
      exact ⟨code, rfl⟩
  have pubkeys (p q : Ptr) : pubkeyEq p q (Withdrawal.workspaceState s) =
      .ok (decide (readPubkey s p = readPubkey s q)) (Withdrawal.workspaceState s) :=
    (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩
  have workspaceRead (p : Ptr) : (Withdrawal.workspaceState s).readU64 p = s.readU64 p := rfl
  have publicError := SourceWithdrawalModel.validation_error s input specs code layout count opcode rejected
  simp only [SolanaM.runEntry, publicError]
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
  simp only [SvmState.readU8] at opcode
  repeat' first
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
        SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
        next0, next1, next2, end3, skip, layout.ixLenEq, opcode, boolW, beq_iff_eq, UInt8.toUInt64_inj]
  by_cases a : s.mem (input + 8) = 255
  · simp only [a]
    source_steps
    simp only [SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes, SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW]
    by_cases v : s.mem (accPtr input specs 1) = 255
    · simp only [v]
      source_steps
      simp only [SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes, SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW]
      by_cases r : s.mem (accPtr input specs 2) = 255
      · repeat' first
          | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
          | simp only [SourceHelpers.word_mask, SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes, SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW,
              opcode, a, v, r, boolW]
        by_cases signerZero : s.mem (input + 8 + 1) = 0
        · have codeEq : code = Err.missingRequiredSignature := by
            simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
              requireSigner, AccountView.requireSigner, AccountView.isSigner, Pure.pure,
              Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
              SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, a, v, r, signerZero]
              using rejected.symm
          subst code
          simp only [signerZero]
          source_steps
        · simp only [signerZero, ↓reduceIte]
          source_steps
          simp only [SourceHelpers.word_mask, SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes,
            SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW]
          by_cases vaultZero : s.mem (accPtr input specs 1 + 2) = 0
          · have codeEq : code = Err.invalidAccountData := by
              simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                requireSigner, AccountView.requireSigner, AccountView.isSigner,
                requireWritable, AccountView.requireWritable, AccountView.isWritable, Pure.pure,
                Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                a, v, r, signerZero, vaultZero] using rejected.symm
            subst code
            simp only [vaultZero]
            source_steps
          · simp only [vaultZero, ↓reduceIte]
            source_steps
            simp only [SourceHelpers.word_mask, SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes,
              SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW]
            by_cases recipientZero : s.mem (accPtr input specs 2 + 2) = 0
            · have codeEq : code = Err.invalidAccountData := by
                simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                  requireSigner, AccountView.requireSigner, AccountView.isSigner,
                  requireWritable, AccountView.requireWritable, AccountView.isWritable, Pure.pure,
                  Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                  SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                  a, v, r, signerZero, vaultZero, recipientZero] using rejected.symm
              subst code
              simp only [recipientZero]
              source_steps
            · simp only [recipientZero, ↓reduceIte]
              source_steps
              simp only [SourceHelpers.word_mask]
              by_cases ownerEq : readPubkey s (accPtr input specs 1 + 40) =
                  readPubkey s (afterAccsPtr input specs + 8 + 9)
              · have ownerValue := SourcePubkeyEq.result_of_equal s _ _ ownerEq
                simp only [ownerValue]
                source_steps
                simp only [SourceHelpers.word_mask, SourceHelpers.byte_mask, ← svmState_readU8_eq_loadBytes,
                  SvmState.readU8, beq_iff_eq, UInt8.toUInt64_inj, boolW]
                by_cases execZero : s.mem (accPtr input specs 1 + 3) = 0
                · simp only [execZero]
                  source_steps
                  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, beq_iff_eq, boolW]
                  by_cases dataLen : s.readU64 (accPtr input specs 1 + 80) = 144
                  · simp only [dataLen]
                    source_steps
                    simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, beq_iff_eq, boolW]
                    by_cases initialized : s.readU64 (accPtr input specs 1 + 88) = magic
                    · simp only [initialized]
                      source_steps
                      simp only [SourceHelpers.word_mask]
                      by_cases aliasEq : readPubkey s (accPtr input specs 1 + 8) = readPubkey s (accPtr input specs 2 + 8)
                      · have aliasValue := SourcePubkeyEq.result_of_equal s _ _ aliasEq
                        simp only [aliasValue]
                        have codeEq : code = Err.invalidAccountData := by
                          simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                            requireSigner, AccountView.requireSigner, AccountView.isSigner,
                            requireWritable, AccountView.requireWritable, AccountView.isWritable,
                            requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                            SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                            ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                            AccountView.isExecutable, ABI.accIsExecutableOffset, execZero,
                            AccountView.dataLen, ABI.accDataLenOffset, rawLoadU64, workspaceRead, stateSize, dataLen,
                            AccountView.readDataU64, AccountView.dataPtr, ABI.accDataOffset, loadU64, initialized,
                            requireKeyNe, AccountView.keyPtr, ABI.accKeyOffset, aliasEq] using rejected.symm
                        subst code
                        source_steps
                      · have aliasValue := SourcePubkeyEq.result_of_ne s _ _ aliasEq
                        refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) aliasValue _ _)) ?_
                        source_steps
                        simp only [SourceHelpers.word_mask]
                        by_cases recipientEq : readPubkey s (accPtr input specs 1 + 88 + 104) =
                            readPubkey s (accPtr input specs 2 + 8)
                        · have recipientValue := SourcePubkeyEq.result_of_equal s _ _ recipientEq
                          simp only [recipientValue]
                          source_steps
                          simp only [SourceHelpers.word_mask]
                          have invalidSimple := invalid
                          simp only [WithdrawalValidation.Conditions, SourceLayout.first_account,
                            AccountView.ownerPtr, AccountView.keyPtr, AccountView.dataPtr, SvmState.readU8,
                            ABI.nonDupMarker, ABI.accOwnerOffset, ABI.accKeyOffset, ABI.accDataOffset,
                            ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset,
                            ABI.accDataLenOffset, stateSize, ownerOff, keyAOff, keyBOff, keyCOff] at invalidSimple
                          have noA : readPubkey s (accPtr input specs 1 + 88 + 8) ≠ readPubkey s (input + 8 + 8) := by
                            intro key
                            exact invalidSimple ⟨a,v,r,signerZero,vaultZero,recipientZero,ownerEq,execZero,
                              dataLen,initialized,aliasEq,recipientEq,Or.inl key⟩
                          have noB : readPubkey s (accPtr input specs 1 + 88 + 40) ≠ readPubkey s (input + 8 + 8) := by
                            intro key
                            exact invalidSimple ⟨a,v,r,signerZero,vaultZero,recipientZero,ownerEq,execZero,
                              dataLen,initialized,aliasEq,recipientEq,Or.inr (Or.inl key)⟩
                          have noC : readPubkey s (accPtr input specs 1 + 88 + 72) ≠ readPubkey s (input + 8 + 8) := by
                            intro key
                            exact invalidSimple ⟨a,v,r,signerZero,vaultZero,recipientZero,ownerEq,execZero,
                              dataLen,initialized,aliasEq,recipientEq,Or.inr (Or.inr key)⟩
                          have aValue := SourcePubkeyEq.result_of_ne s _ _ noA
                          refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) aValue _ _)) ?_
                          source_steps
                          have bValue := SourcePubkeyEq.result_of_ne s _ _ noB
                          refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) bValue _ _)) ?_
                          source_steps
                          have cValue := SourcePubkeyEq.result_of_ne s _ _ noC
                          refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) cValue _ _)) ?_
                          have codeEq : code = Err.missingRequiredSignature := by
                            simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                            requireSigner, AccountView.requireSigner, AccountView.isSigner,
                            requireWritable, AccountView.requireWritable, AccountView.isWritable,
                            requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                            SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                            ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                            AccountView.isExecutable, ABI.accIsExecutableOffset, execZero,
                            AccountView.dataLen, ABI.accDataLenOffset, rawLoadU64, workspaceRead, stateSize, dataLen,
                            AccountView.readDataU64, AccountView.dataPtr, ABI.accDataOffset, loadU64, initialized,
                              requireKeyNe, AccountView.keyPtr, ABI.accKeyOffset, aliasEq, ownerOff, recipientEq, keyAOff, keyBOff, keyCOff, noA, noB, noC] using rejected.symm
                          subst code
                          source_steps
                        · have recipientValue := SourcePubkeyEq.result_of_ne s _ _ recipientEq
                          refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) recipientValue _ _)) ?_
                          have codeEq : code = Err.illegalOwner := by
                            simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                            requireSigner, AccountView.requireSigner, AccountView.isSigner,
                            requireWritable, AccountView.requireWritable, AccountView.isWritable,
                            requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                            SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                            ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                            AccountView.isExecutable, ABI.accIsExecutableOffset, execZero,
                            AccountView.dataLen, ABI.accDataLenOffset, rawLoadU64, workspaceRead, stateSize, dataLen,
                            AccountView.readDataU64, AccountView.dataPtr, ABI.accDataOffset, loadU64, initialized,
                              requireKeyNe, AccountView.keyPtr, ABI.accKeyOffset, aliasEq, ownerOff, recipientEq]
                              using rejected.symm
                          subst code
                          source_steps
                    · have codeEq : code = Err.uninitializedAccount := by
                        simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                    requireSigner, AccountView.requireSigner, AccountView.isSigner,
                    requireWritable, AccountView.requireWritable, AccountView.isWritable,
                    requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                    SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                    ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                          AccountView.isExecutable, ABI.accIsExecutableOffset, execZero,
                          AccountView.dataLen, ABI.accDataLenOffset, rawLoadU64, workspaceRead, stateSize, dataLen,
                          AccountView.readDataU64, AccountView.dataPtr, ABI.accDataOffset, loadU64, initialized]
                          using rejected.symm
                      subst code
                      simp only [initialized, ↓reduceIte]
                      source_steps
                  · have codeEq : code = Err.invalidAccountData := by
                      simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                    requireSigner, AccountView.requireSigner, AccountView.isSigner,
                    requireWritable, AccountView.requireWritable, AccountView.isWritable,
                    requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                    SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                    ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                        AccountView.isExecutable, ABI.accIsExecutableOffset, execZero,
                        AccountView.dataLen, ABI.accDataLenOffset, rawLoadU64, workspaceRead, stateSize, dataLen]
                        using rejected.symm
                    subst code
                    simp only [dataLen, ↓reduceIte]
                    source_steps
                · have codeEq : code = Err.invalidAccountData := by
                    simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                    requireSigner, AccountView.requireSigner, AccountView.isSigner,
                    requireWritable, AccountView.requireWritable, AccountView.isWritable,
                    requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                    SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                    ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq,
                      AccountView.isExecutable, ABI.accIsExecutableOffset, execZero] using rejected.symm
                  subst code
                  simp only [execZero, ↓reduceIte]
                  source_steps
              · have ownerValue := SourcePubkeyEq.result_of_ne s _ _ ownerEq
                refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) ownerValue _ _)) ?_
                have codeEq : code = Err.illegalOwner := by
                  simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
                    requireSigner, AccountView.requireSigner, AccountView.isSigner,
                    requireWritable, AccountView.requireWritable, AccountView.isWritable,
                    requireKeyEq, pubkeys, AccountView.ownerPtr, Pure.pure,
                    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
                    SourceLayout.first_account, ABI.nonDupMarker, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
                    ABI.accOwnerOffset, a, v, r, signerZero, vaultZero, recipientZero, ownerEq] using rejected.symm
                subst code
                source_steps
      · have codeEq : code = Err.invalidAccountData := by
          simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
            SourceLayout.first_account, ABI.nonDupMarker, a, v, r] using rejected.symm
        subst code
        simp only [r, ↓reduceIte]
        source_steps
    · have codeEq : code = Err.invalidAccountData := by
        simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
          Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawLoadU8, SvmState.readU8,
          SourceLayout.first_account, ABI.nonDupMarker, a, v] using rejected.symm
      subst code
      simp only [v, ↓reduceIte]
      source_steps
  · have codeEq : code = Err.invalidAccountData := by
      simpa [validateWithdrawal, requireNonDup, AccountView.requireNonDup,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, rawLoadU8, SvmState.readU8,
        SourceLayout.first_account, ABI.nonDupMarker, a] using rejected.symm
    subst code
    simp only [a, ↓reduceIte]
    source_steps

end VaultV1.Proofs.SourceWithdrawalRejected
