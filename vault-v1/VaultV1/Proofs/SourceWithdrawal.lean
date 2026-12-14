import VaultV1.Proofs.SourceSummary
import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Withdrawal
import VaultV1.Proofs.Dispatch

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs

namespace VaultV1.Proofs.SourceWithdrawal

/- Select an actual lexical join as the intermediate state of transitivity.
This only constructs ordinary kernel-checked `steps_trans` applications. -/
open Lean Lean.Elab.Tactic Lean.Meta in
elab "withdrawal_split_join " j:num : tactic => do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  let args := target.getAppArgs
  let before ← whnf args[2]!
  let parts := before.getAppArgs
  let jump ← whnf (← mkAppM ``jmpTarget #[parts[1]!, mkNatLit j.getNat,
    (← mkListLit (mkConst ``MonoAtom) [])])
  unless jump.isAppOf ``Option.some do throwError "join target is unavailable"
  let pair := jump.getAppArgs[1]!
  let env := mkProj ``Prod 0 pair
  let code := mkProj ``Prod 1 pair
  let middle ← mkAppM ``MonoState.running #[code, env, parts[2]!, parts[3]!]
  let trans ← mkAppOptM ``SourceHelpers.steps_trans #[some args[0]!, some args[1]!,
    some args[2]!, some middle, some args[3]!]
  replaceMainGoal (← goal.apply trans)

/-- Successful real withdrawal reaches a matching normal halt of the exact
extracted public entrypoint, including dispatch, account parsing, authorization,
Rent syscall, checked arithmetic and both balance writes. -/
theorem successful_with_layout (s t : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (source : withdraw input s = .ok () t) :
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False)) ⟨0, t.mem, t.toMeta⟩ := by
  obtain ⟨bufferNonzero, bufferLow, bufferAligned⟩ := Withdrawal.workspace_geometry s room low aligned
  have bufferStack : (Withdrawal.workspacePointer s).toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨authority, vault, recipientAccount, ix, programId, reserve, u,
    _, parsed, _, _, _, reserveRun, transferRun⟩ :=
    WithdrawalAt.success_steps ((Withdrawal.run_eq input s).symm.trans source)
  obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, _, _, _⟩ :=
    (Withdrawal.workspace_layout layout).parseStrict3_ok parsed
  have rentValue := vaultReserveAt_exact bufferNonzero bufferStack bufferAligned reserveRun
  obtain ⟨enough, storage, positive, creditRoom, finalState⟩ := (Transfer.ok_iff ..).mp transferRun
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
  have policy := (Withdrawal.successful layout room low aligned source).2.2.2.1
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
  ·
    refine SourceReserve.compose (Withdrawal.workspaceState s) (Withdrawal.workspacePointer s)
      (Withdrawal.workspacePointer s) _ ⟨_, _⟩ _ [] _
      (by simp only [↓SourceReserve.lookup_bind, ↓SourceReserve.lookup_jp, ↓reduceIte]; rfl)
      (by simp only [↓SourceReserve.lookup_bind, ↓SourceReserve.lookup_jp, ↓reduceIte]; rfl)
      (by simp only [MonoEnv.findJp]; rfl)
      bufferNonzero bufferStack bufferAligned rentValue.1 ?_
    · intro raw v rawRun
      have wrapped : vaultReserveAt (Withdrawal.workspacePointer s) (Withdrawal.workspaceState s) =
          .ok (retainedReserve raw) v := by
        simp [vaultReserveAt, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawRun]
      have same := SvmStep.ok.inj (reserveRun.symm.trans wrapped)
      obtain ⟨valueEq, stateEq⟩ := same
      subst v
      simp only [Transfer.balance, Transfer.lamportPtr, ABI.accLamportsOffset] at enough storage positive creditRoom finalState
      repeat' first
        | exact .refl _
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes,
            ← valueEq, enough, storage, positive, creditRoom, decide_true, boolW, ↓reduceIte]
      rw [finalState, SourceMemory.writeU64_state, SourceMemory.writeU64_state]
      exact .refl _

/-- Compiler observation parameters do not alter the actual source initial state. -/
theorem initial_of_rep (m : MonoProgram) (x : Input) (s : SvmState)
    (represented : EntrypointSemantics.InputRep x s) :
    MonoState.init m x = MonoState.init m (Input.ofSvmState x.ptr s s.stackSp 0 (fun _ => False)) := by
  simp only [MonoState.init, Input.ofSvmState, represented.1, represented.2.1, represented.2.2]

/-- The matching halt is independent of the observation's private region and
rodata placement. Instruction length, account count, and opcode follow from the
actual successful handler run rather than being separate policy assumptions. -/
theorem successful (x : Input) (s t : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (run : withdraw x.ptr s = .ok () t) :
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x ⟨0, t.mem, t.toMeta⟩ := by
  obtain ⟨count, len, opcode, _⟩ := Withdrawal.successful layout room low aligned run
  subst ixLen
  unfold MonoHalts
  rw [initial_of_rep _ x s represented]
  exact successful_with_layout s t x.ptr specs layout count opcode room low aligned run

/-- Pointwise semantic correspondence for a successful public withdrawal. This
constructs the extracted-source halt; it does not assume compiler correspondence. -/
theorem correspondence (x : Input) (s t : SvmState) (specs : List SerializedAccSpec)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs 9)
    (opcode : s.readU8 (afterAccsPtr x.ptr specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (run : entrypoint x.ptr s = .ok () t) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  have actual := (Dispatch.withdrawal layout opcode).symm.trans run
  refine ⟨⟨0, t.mem, t.toMeta⟩, successful x s t specs 9 represented layout room low aligned actual, ?_⟩
  simp only [SolanaM.runEntry, run]
  exact EntrypointSemantics.OutputRep.of_exact rfl rfl rfl

/-- Constructive source and extracted-source liveness from concrete parsed
permissions, current supported Rent, sufficient spendable funds, and recipient
capacity. No successful execution or halting premise is required. -/
theorem succeeds (x : Input) (s : SvmState) (specs : List SerializedAccSpec)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr x.ptr specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions s (accPtr x.ptr specs 0) (accPtr x.ptr specs 1)
      (accPtr x.ptr specs 2) (afterAccsPtr x.ptr specs + 8 + 9))
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (enough : (s.readU64 (afterAccsPtr x.ptr specs + 8 + 1)).toNat ≤
      (Transfer.balance s (accPtr x.ptr specs 1)).toNat)
    (storage : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (Transfer.balance s (accPtr x.ptr specs 1)).toNat -
        (s.readU64 (afterAccsPtr x.ptr specs + 8 + 1)).toNat)
    (capacity : (Transfer.balance s (accPtr x.ptr specs 2)).toNat +
      (s.readU64 (afterAccsPtr x.ptr specs + 8 + 1)).toNat < 2 ^ 64) :
    ∃ t, entrypoint x.ptr s = .ok () t ∧
      MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x ⟨0, t.mem, t.toMeta⟩ := by
  obtain ⟨t, run⟩ := Withdrawal.succeeds s x.ptr specs layout count opcode policy
    stackRoom stackLow stackAligned supported enough storage capacity
  exact ⟨t, (Dispatch.withdrawal layout opcode).trans run,
    successful x s t specs 9 represented layout stackRoom stackLow stackAligned run⟩

end VaultV1.Proofs.SourceWithdrawal
