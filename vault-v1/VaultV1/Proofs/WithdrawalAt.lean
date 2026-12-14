import VaultV1.Program
import VaultV1.Proofs.Rent
import VaultV1.Proofs.Transfer
import VaultV1.Proofs.WithdrawalValidation
import LeanSVM.Verify.InputCpiSpecs

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.WithdrawalAt

/-! Whole-withdrawal reasoning over authenticated serialized input. Layout and
stack premises are runtime geometry, not desired balance or authorization results.
This does not certify compiled bytecode or the external signature verifier. -/

private theorem reserve_account_exact {buffer result : UInt64} {s t : SvmState}
    (nonzero : buffer ≠ 0) (low : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0) (run : vaultReserveAt buffer s = .ok result t) :
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    result.toNat = effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  obtain ⟨supported, value, frame⟩ := vaultReserveAt_exact nonzero (by omega) aligned run
  exact ⟨supported, value, fun x hx => frame x (Or.inr (by omega))⟩

private theorem reserve_error_account_frame {buffer code : UInt64} {s t : SvmState}
    (nonzero : buffer ≠ 0) (low : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0) (run : vaultReserveAt buffer s = .err code t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  intro x hx
  exact vaultReserveAt_error_frame nonzero (by omega) aligned run x (Or.inr (by omega))

/-- A nonduplicate serialized slot contains a valid lamport word in account memory. -/
theorem lamport_geometry {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    {k : Nat} (index : k < specs.length) (nondup : (specs[k]'index).isDup = false) :
    let p := accPtr input specs k
    (Transfer.lamportPtr p).toNat = p.toNat + 72 ∧
    ACC_MEM_LO.toNat ≤ (Transfer.lamportPtr p).toNat ∧
    (Transfer.lamportPtr p).toNat + 8 ≤ 2 ^ 64 ∧
    80 ≤ (specs[k]'index).stride.toNat := by
  have slot := layout.slotsValid k index
  simp only [ValidAccSlot, nondup, Bool.false_eq_true, ↓reduceIte] at slot
  have stride := accStride_bounds (specs[k]'index).dataLen slot.2.2.2.2.2.2.2.2
  have strideEq : (specs[k]'index).stride =
      ((specs[k]'index).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, nondup]
  rw [← strideEq] at stride
  have ptr := layout.accPtr_toNat (Nat.le_of_lt index)
  have total := accOffsetNat_add_stride_le_total index
  have noWrap := layout.noWrap
  have lower := layout.aboveAccLo
  have lamport : (Transfer.lamportPtr (accPtr input specs k)).toNat =
      (accPtr input specs k).toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change (accPtr input specs k).toNat + 72 < 2 ^ 64; omega)]
    rfl
  refine ⟨lamport, ?_, ?_, ?_⟩
  all_goals omega

/-- Distinct parsed nonduplicate slots have disjoint lamport words. -/
theorem lamports_disjoint {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    {i j : Nat} (hi : i < specs.length) (hj : j < specs.length) (different : i ≠ j)
    (ni : (specs[i]'hi).isDup = false) (nj : (specs[j]'hj).isDup = false) :
    spansDisjoint (Transfer.lamportPtr (accPtr input specs i)) 8
      (Transfer.lamportPtr (accPtr input specs j)) 8 := by
  obtain ⟨pi, _, _, si⟩ := lamport_geometry layout hi ni
  obtain ⟨pj, _, _, sj⟩ := lamport_geometry layout hj nj
  have disjoint := layout.slots_disjoint hi hj different
  unfold spansDisjoint at disjoint ⊢
  rw [pi, pj]
  change _ + 8 ≤ _ ∨ _ + 8 ≤ _
  rcases disjoint with left | right
  · left
    omega
  · right
    omega

/-- Elimination of the actual wrapper, including the exact instruction length and opcode. -/
theorem success_steps {buffer input : Ptr} {s t : SvmState} (run : withdrawAt buffer input s = .ok () t) :
    ∃ authority vault recipient ix programId reserve u,
      s.readU64 input = 3 ∧
      Input.parseStrict3 input Err.invalidAccountData s = .ok (authority, vault, recipient, ix, programId) s ∧
      ix.len = 9 ∧ s.readU8 ix.ptr = 1 ∧
      WithdrawalValidation.Conditions s authority vault recipient programId ∧
      vaultReserveAt buffer s = .ok reserve u ∧
      transferWithReserve vault recipient (u.readU64 (ix.ptr + 1)) reserve u = .ok () t := by
  unfold withdrawAt at run
  obtain ⟨count, s1, countRun, tail1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp countRun
  obtain ⟨_, s2, checkCount, tail2⟩ := (bind_ok_iff ..).mp tail1
  obtain ⟨countOk, rfl⟩ := (require_ok_iff ..).mp checkCount
  have countEq : s2.readU64 input = 3 := by simpa using countOk
  obtain ⟨⟨authority, vault, recipient, ix, programId⟩, s3, parsed, tail3⟩ := (bind_ok_iff ..).mp tail2
  obtain ⟨rfl, _, _, _, _⟩ := Input.parseStrict3_sound input Err.invalidAccountData s2 s3
    authority vault recipient ix programId parsed
  obtain ⟨_, s4, checkLen, tail4⟩ := (bind_ok_iff ..).mp tail3
  obtain ⟨lenOk, rfl⟩ := (require_ok_iff ..).mp checkLen
  have lenEq : ix.len = 9 := by simpa using lenOk
  obtain ⟨op, s5, loadOp, tail5⟩ := (bind_ok_iff ..).mp tail4
  obtain ⟨opEq, rfl⟩ := (loadU8_ok_iff ..).mp loadOp
  obtain ⟨_, s6, checkOp, tail6⟩ := (bind_ok_iff ..).mp tail5
  obtain ⟨opOk, rfl⟩ := (require_ok_iff ..).mp checkOp
  have opValue : s6.readU8 ix.ptr = 1 := by
    have opOne : op = 1 := by simpa using opOk
    simpa using opEq.symm.trans opOne
  obtain ⟨_, s7, validation, tail7⟩ := (bind_ok_iff ..).mp tail6
  have validation' : validateWithdrawal authority vault recipient programId s6 = .ok () s7 := by
    simpa only [Subsingleton.elim (α := Unit) _ ()] using validation
  obtain ⟨policy, rfl⟩ := (WithdrawalValidation.ok_iff ..).mp validation'
  obtain ⟨reserve, u, rentRun, tail8⟩ := (bind_ok_iff ..).mp tail7
  obtain ⟨amount, v, amountRun, transfer⟩ := (bind_ok_iff ..).mp tail8
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp amountRun
  exact ⟨authority, vault, recipient, ix, programId, reserve, v,
    countEq, parsed, lenEq, opValue, policy, rentRun, transfer⟩

/-- A word in account memory is unaffected by the rent adapter's stack scratch. -/
private theorem account_word_preserved {s t : SvmState} {p : Ptr}
    (bound : p.toNat + 8 ≤ 2 ^ 64) (lower : ACC_MEM_LO.toNat ≤ p.toNat)
    (frame : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_memEqRange bound
  intro x inside
  exact frame x (Nat.le_trans lower inside.1)

/-- The wrapper's full successful behavior over a valid serialized runtime input.
All account and amount geometry follows from parsing; no debit/credit or reserve
conclusion is assumed. The only modified account bytes are the two lamport words. -/
theorem successful {buffer : Ptr} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .ok () t) :
    let authority := accPtr input specs 0
    let vault := accPtr input specs 1
    let recipient := accPtr input specs 2
    let ixPtr := afterAccsPtr input specs + 8
    let amount := s.readU64 (ixPtr + 1)
    specs.length = 3 ∧ ixLen = 9 ∧ s.readU8 ixPtr = 1 ∧
    WithdrawalValidation.Conditions s authority vault recipient (ixPtr + ixLen) ∧
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    (Transfer.balance t vault).toNat + amount.toNat = (Transfer.balance s vault).toNat ∧
    (Transfer.balance t recipient).toNat = (Transfer.balance s recipient).toNat + amount.toNat ∧
    effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (Transfer.balance t vault).toNat ∧
    0 < (Transfer.balance t vault).toNat ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (Transfer.lamportPtr vault) 8 x → ¬ inSpan (Transfer.lamportPtr recipient) 8 x →
      t.mem x = s.mem x) := by
  obtain ⟨authority, vault, recipient, ix, programId, reserve, u,
    count, parsed, len, opcode, policy, rentRun, transfer⟩ := success_steps run
  obtain ⟨_, h3, rfl, rfl, rfl, rfl, rfl, _, nv, nr⟩ := layout.parseStrict3_ok parsed
  dsimp only at len opcode policy transfer
  have countNat := congrArg UInt64.toNat (layout.numAccsEq.symm.trans count)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.lenLt64] at countNat
  have countEq : specs.length = 3 := countNat
  obtain ⟨_, vaultLow, vaultBound, _⟩ := lamport_geometry layout (by omega) nv
  obtain ⟨_, recipientLow, recipientBound, _⟩ := lamport_geometry layout (by omega) nr
  have separate := lamports_disjoint layout (by omega) (by omega) (by decide : 1 ≠ 2) nv nr
  obtain ⟨supported, reserveValue, rentFrame⟩ := reserve_account_exact bufferNonzero bufferLow bufferAligned rentRun
  have vaultSame := account_word_preserved vaultBound vaultLow rentFrame
  have recipientSame := account_word_preserved recipientBound recipientLow rentFrame
  have afterNat : (afterAccsPtr input specs).toNat = input.toNat + 8 + totalAccsBytes specs :=
    layout.accPtr_toNat (Nat.le_refl _)
  have noWrap := layout.noWrap
  have lower := layout.aboveAccLo
  have ixNat : (afterAccsPtr input specs + 8).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 := by
    rw [u64_add_toNat_noWrap (by change (afterAccsPtr input specs).toNat + 8 < 2 ^ 64; omega)]
    rw [afterNat]
    rfl
  have amountNat : (afterAccsPtr input specs + 8 + 1).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 + 1 := by
    rw [u64_add_toNat_noWrap (by change (afterAccsPtr input specs + 8).toNat + 1 < 2 ^ 64; omega)]
    rw [ixNat]
    rfl
  have amountSame : u.readU64 (afterAccsPtr input specs + 8 + 1) =
      s.readU64 (afterAccsPtr input specs + 8 + 1) :=
    account_word_preserved (by rw [amountNat]; omega) (by rw [amountNat]; omega) rentFrame
  rw [amountSame] at transfer
  obtain ⟨debit, credit⟩ := Transfer.exact_balances vaultBound recipientBound separate transfer
  obtain ⟨storage, positive⟩ := Transfer.reserve_and_nonzero vaultBound recipientBound separate transfer
  change Transfer.balance u (accPtr input specs 1) = Transfer.balance s (accPtr input specs 1) at vaultSame
  change Transfer.balance u (accPtr input specs 2) = Transfer.balance s (accPtr input specs 2) at recipientSame
  rw [vaultSame] at debit
  rw [recipientSame] at credit
  rw [reserveValue] at storage
  refine ⟨countEq, len, opcode, policy, supported, debit, credit, storage, positive, ?_⟩
  intro x isAccount outsideVault outsideRecipient
  exact (Transfer.frame vaultBound recipientBound transfer x outsideVault outsideRecipient).trans
    (rentFrame x isAccount)

private theorem instruction_word_geometry {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) :
    let p := afterAccsPtr input specs + 8 + 1
    p.toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ p.toNat := by
  have afterNat : (afterAccsPtr input specs).toNat = input.toNat + 8 + totalAccsBytes specs :=
    layout.accPtr_toNat (Nat.le_refl _)
  have noWrap := layout.noWrap
  have lower := layout.aboveAccLo
  have ixNat : (afterAccsPtr input specs + 8).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 := by
    rw [u64_add_toNat_noWrap (by change (afterAccsPtr input specs).toNat + 8 < 2 ^ 64; omega)]
    rw [afterNat]
    rfl
  have amountNat : (afterAccsPtr input specs + 8 + 1).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 + 1 := by
    rw [u64_add_toNat_noWrap (by change (afterAccsPtr input specs + 8).toNat + 1 < 2 ^ 64; omega)]
    rw [ixNat]
    rfl
  constructor
  all_goals rw [amountNat]
  all_goals omega

/-- Constructive execution of the complete withdrawal from concrete input conditions.
The balance conditions permit every affordable partial amount and a full spendable
withdrawal that leaves a positive reserve, with no successful-run premise. -/
theorem succeeds (buffer : Ptr) (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions s (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9))
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (enough : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat ≤
      (Transfer.balance s (accPtr input specs 1)).toNat)
    (storage : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (Transfer.balance s (accPtr input specs 1)).toNat -
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat)
    (room : (Transfer.balance s (accPtr input specs 2)).toNat +
      (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat < 2 ^ 64) :
    ∃ t, withdrawAt buffer input s = .ok () t := by
  have positive : 0 < (Transfer.balance s (accPtr input specs 1)).toNat -
      (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat := by
    have minimumPositive := effectiveReserve_positive s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits
    omega
  have h3 : 3 ≤ specs.length := by omega
  have countWord : s.readU64 input = 3 := by rw [layout.numAccsEq, count]; rfl
  have ma := policy.1
  have mv := policy.2.1
  have mr := policy.2.2.1
  have nv := nonDup_of_marker_on_validInput layout (by omega : 1 < specs.length) mv
  have nr := nonDup_of_marker_on_validInput layout (by omega : 2 < specs.length) mr
  have parsed : Input.parseStrict3 input Err.invalidAccountData s =
      .ok (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2,
        {ptr := afterAccsPtr input specs + 8, len := 9}, afterAccsPtr input specs + 8 + 9) s := by
    simp [Input.parseStrict3, Bind.bind, SolanaM.bind, layout.parse3_valid h3,
      AccountView.requireNonDup, rawLoadU8, SvmState.readU8, ma, mv, mr, SolanaM.require, SolanaM.pure]
  have validate := WithdrawalValidation.succeeds _ _ _ _ s policy
  obtain ⟨reserve, u, rentRun, reserveValue⟩ :=
    vaultReserveAt_succeeds buffer s bufferNonzero (by omega) bufferAligned supported
  obtain ⟨_, _, rentFrame⟩ := reserve_account_exact bufferNonzero bufferLow bufferAligned rentRun
  obtain ⟨_, vaultLow, vaultBound, _⟩ := lamport_geometry layout (by omega) nv
  obtain ⟨_, recipientLow, recipientBound, _⟩ := lamport_geometry layout (by omega) nr
  have vaultSame := account_word_preserved vaultBound vaultLow rentFrame
  have recipientSame := account_word_preserved recipientBound recipientLow rentFrame
  change Transfer.balance u (accPtr input specs 1) = Transfer.balance s (accPtr input specs 1) at vaultSame
  change Transfer.balance u (accPtr input specs 2) = Transfer.balance s (accPtr input specs 2) at recipientSame
  obtain ⟨amountBound, amountLow⟩ := instruction_word_geometry layout
  have amountSame := account_word_preserved amountBound amountLow rentFrame
  have transfer := Transfer.succeeds (accPtr input specs 1) (accPtr input specs 2)
    (u.readU64 (afterAccsPtr input specs + 8 + 1)) reserve u
    (by simpa only [vaultSame, amountSame] using enough)
    (by simpa only [vaultSame, amountSame, reserveValue] using storage)
    (by simpa only [vaultSame, amountSame] using positive)
    (by simpa only [recipientSame, amountSame] using room)
  refine ⟨(u.writeU64 (Transfer.lamportPtr (accPtr input specs 1))
    (Transfer.balance u (accPtr input specs 1) - u.readU64 (afterAccsPtr input specs + 8 + 1))).writeU64
      (Transfer.lamportPtr (accPtr input specs 2))
      (Transfer.balance u (accPtr input specs 2) + u.readU64 (afterAccsPtr input specs + 8 + 1)), ?_⟩
  simpa [withdrawAt, Input.numAccounts, rawLoadU64, loadU8, rawLoadU8, countWord, parsed,
    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, opcode, validate, rentRun, loadU64]
    using transfer

/-- Complete-handler conservation in natural numbers, rather than modulo 2^64. -/
theorem conserves {buffer : Ptr} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .ok () t) :
    (Transfer.balance t (accPtr input specs 1)).toNat +
      (Transfer.balance t (accPtr input specs 2)).toNat =
    (Transfer.balance s (accPtr input specs 1)).toNat +
      (Transfer.balance s (accPtr input specs 2)).toNat := by
  obtain ⟨_, _, _, _, _, debit, credit, _⟩ := successful layout bufferNonzero bufferLow bufferAligned run
  omega

/-- A successful exact request for the entire spendable balance leaves exactly
current storage reserve, preserving the account instead of closing it. -/
theorem full_withdrawal {buffer : Ptr} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .ok () t)
    (full : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat =
      (Transfer.balance s (accPtr input specs 1)).toNat -
        effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    (Transfer.balance t (accPtr input specs 1)).toNat =
      effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits := by
  obtain ⟨_, _, _, _, _, debit, _, reserve, _⟩ := successful layout bufferNonzero bufferLow bufferAligned run
  omega

/-- A successful request smaller than the spendable balance leaves spendable SOL. -/
theorem partial_withdrawal {buffer : Ptr} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .ok () t)
    (partialAmount : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat <
      (Transfer.balance s (accPtr input specs 1)).toNat -
        effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits <
      (Transfer.balance t (accPtr input specs 1)).toNat := by
  obtain ⟨_, _, _, _, _, debit, _⟩ := successful layout bufferNonzero bufferLow bufferAligned run
  omega

private def stepState {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

/-- Even duplicate-account rejection by the strict parser leaves input state unchanged. -/
private theorem parser_state {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen) (h3 : 3 ≤ specs.length) :
    stepState (Input.parseStrict3 input Err.invalidAccountData s) = s := by
  by_cases m0 : s.mem (accPtr input specs 0) = ABI.nonDupMarker
  all_goals by_cases m1 : s.mem (accPtr input specs 1) = ABI.nonDupMarker
  all_goals by_cases m2 : s.mem (accPtr input specs 2) = ABI.nonDupMarker
  all_goals
    simp [Input.parseStrict3, Bind.bind, SolanaM.bind, layout.parse3_valid h3,
      AccountView.requireNonDup, rawLoadU8, SvmState.readU8, m0, m1, m2,
      SolanaM.require, Pure.pure, SolanaM.pure, SolanaM.fail, stepState]

/-- Every rejected complete withdrawal preserves all account-memory bytes.
This is a property of the actual handler before any transaction rollback; scratch
stack memory may have changed while reading the current Rent sysvar. -/
theorem error_frame {buffer : Ptr} {s t : SvmState} {input code : UInt64} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .err code t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  unfold withdrawAt Input.numAccounts rawLoadU64 at run
  simp only [Bind.bind, SolanaM.bind] at run
  by_cases count : s.readU64 input = 3
  · simp only [count, beq_self_eq_true, SolanaM.require, ↓reduceIte, SolanaM.pure] at run
    have countNat := congrArg UInt64.toNat (layout.numAccsEq.symm.trans count)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.lenLt64] at countNat
    have h3 : 3 ≤ specs.length := by change specs.length = 3 at countNat; omega
    cases parsed : Input.parseStrict3 input Err.invalidAccountData s with
    | err parseCode u =>
      have unchanged := parser_state layout h3
      rw [parsed] at unchanged
      change u = s at unchanged
      subst u
      simp only [parsed] at run
      cases run
      exact fun _ _ => rfl
    | ok value u =>
      rcases value with ⟨authority, vault, recipient, ix, programId⟩
      obtain ⟨sameState, _, _, _, _⟩ :=
        Input.parseStrict3_sound input Err.invalidAccountData s u authority vault recipient ix programId parsed
      subst u
      simp only [parsed] at run
      by_cases len : ix.len = 9
      · simp only [len, beq_self_eq_true, ↓reduceIte, SolanaM.pure] at run
        simp only [loadU8, rawLoadU8] at run
        by_cases opcode : s.readU8 ix.ptr = 1
        · simp only [UInt64.add_zero, opcode, beq_self_eq_true, ↓reduceIte, SolanaM.pure] at run
          cases validation : validateWithdrawal authority vault recipient programId s with
          | err validationCode v =>
            have unchanged := WithdrawalValidation.error_unchanged validation
            subst v
            simp only [validation] at run
            cases run
            exact fun _ _ => rfl
          | ok resultUnit v =>
            cases resultUnit
            obtain ⟨_, sameState⟩ := (WithdrawalValidation.ok_iff ..).mp validation
            subst v
            simp only [validation] at run
            cases rentRun : vaultReserveAt buffer s with
            | err rentCode v =>
              have frame := reserve_error_account_frame bufferNonzero bufferLow bufferAligned rentRun
              simp only [rentRun] at run
              cases run
              exact frame
            | ok reserve v =>
              obtain ⟨_, _, frame⟩ := reserve_account_exact bufferNonzero bufferLow bufferAligned rentRun
              simp only [rentRun, loadU64, rawLoadU64] at run
              have unchanged := Transfer.error_unchanged run
              subst t
              exact frame
        · have opFalse : (s.readU8 ix.ptr == 1) = false := beq_false_of_ne opcode
          simp only [UInt64.add_zero, opFalse, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at run
          cases run
          exact fun _ _ => rfl
      · have lenFalse : (ix.len == 9) = false := beq_false_of_ne len
        simp only [lenFalse, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at run
        cases run
        exact fun _ _ => rfl
  · have countFalse : (s.readU64 input == 3) = false := beq_false_of_ne count
    simp only [countFalse, SolanaM.require, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at run
    cases run
    exact fun _ _ => rfl

/-- Regression for supported zero-rent policy: full withdrawal retains one lamport. -/
theorem full_withdrawal_zero_rent {buffer : Ptr} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (bufferNonzero : buffer ≠ 0) (bufferLow : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (bufferAligned : buffer.toNat % 8 = 0) (run : withdrawAt buffer input s = .ok () t)
    (zeroRate : s.rent.lamportsPerByteYear = 0)
    (full : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat =
      (Transfer.balance s (accPtr input specs 1)).toNat - 1) :
    (Transfer.balance t (accPtr input specs 1)).toNat = 1 := by
  have reserve : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits = 1 := by
    simp [effectiveReserve, minimumReserve, zeroRate]
  have exactBalance := full_withdrawal layout bufferNonzero bufferLow bufferAligned run
    (by simpa only [reserve] using full)
  simpa only [reserve] using exactBalance

end VaultV1.Proofs.WithdrawalAt
