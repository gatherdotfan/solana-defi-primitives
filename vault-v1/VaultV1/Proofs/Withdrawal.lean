import VaultV1.Proofs.WithdrawalAt

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.Withdrawal

/-! Public withdrawal wrapper proofs compose the real 448-byte allocation with
its authoritative buffer-taking handler. Geometry is derived from the runtime
stack and serialized input; no balance or authorization conclusion is assumed. -/

abbrev workspacePointer (s : SvmState) : Ptr := s.stackSp - workspaceSize
abbrev workspaceState (s : SvmState) : SvmState := { s with stackSp := workspacePointer s }

export WithdrawalAt (lamport_geometry lamports_disjoint)

theorem run_eq (input : Ptr) (s : SvmState) :
    withdraw input s = withdrawAt (workspacePointer s) input (workspaceState s) := rfl

theorem workspace_layout {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen) :
    ValidSerializedInput (workspaceState s) input specs ixLen :=
  ⟨layout.aboveAccLo, layout.noWrap, layout.lenLt64, layout.numAccsEq,
    layout.slotsValid, layout.ixLenEq⟩

theorem workspace_geometry (s : SvmState)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    workspacePointer s ≠ 0 ∧ (workspacePointer s).toNat + 24 ≤ ACC_MEM_LO.toNat ∧
      (workspacePointer s).toNat % 8 = 0 := by
  have le : (448 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 448 ≤ s.stackSp.toNat
    omega)
  have sub : (workspacePointer s).toNat = s.stackSp.toNat - 448 :=
    UInt64.toNat_sub_of_le s.stackSp 448 le
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have natZero := congrArg UInt64.toNat zero
    rw [sub] at natZero
    change s.stackSp.toNat - 448 = 0 at natZero
    omega
  · omega
  · omega

theorem successful {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .ok () t) :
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
      t.mem x = s.mem x)  := by
  obtain ⟨nonzero, low, aligned⟩ := workspace_geometry s stackRoom stackLow stackAligned
  have layout' : ValidSerializedInput (workspaceState s) input specs ixLen := workspace_layout layout
  exact WithdrawalAt.successful (s := workspaceState s) layout' nonzero low aligned
    ((run_eq input s).symm.trans run)

theorem succeeds (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 9) (count : specs.length = 3)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions s (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9))
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (enough : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat ≤
      (Transfer.balance s (accPtr input specs 1)).toNat)
    (storage : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (Transfer.balance s (accPtr input specs 1)).toNat -
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat)
    (room : (Transfer.balance s (accPtr input specs 2)).toNat +
      (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat < 2 ^ 64) :
    ∃ t, withdraw input s = .ok () t  := by
  obtain ⟨nonzero, low, aligned⟩ := workspace_geometry s stackRoom stackLow stackAligned
  have layout' : ValidSerializedInput (workspaceState s) input specs 9 := workspace_layout layout
  obtain ⟨t, run⟩ := WithdrawalAt.succeeds (workspacePointer s) (workspaceState s) input specs
    layout' count opcode policy nonzero low aligned supported enough storage room
  exact ⟨t, (run_eq input s).trans run⟩

/-- Complete-handler conservation in natural numbers, rather than modulo 2^64. -/
theorem conserves {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .ok () t) :
    (Transfer.balance t (accPtr input specs 1)).toNat +
      (Transfer.balance t (accPtr input specs 2)).toNat =
    (Transfer.balance s (accPtr input specs 1)).toNat +
      (Transfer.balance s (accPtr input specs 2)).toNat := by
  obtain ⟨_, _, _, _, _, debit, credit, _⟩ := successful layout stackRoom stackLow stackAligned run
  omega

/-- A successful exact request for the entire spendable balance leaves exactly
current storage reserve, preserving the account instead of closing it. -/
theorem full_withdrawal {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .ok () t)
    (full : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat =
      (Transfer.balance s (accPtr input specs 1)).toNat -
        effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    (Transfer.balance t (accPtr input specs 1)).toNat =
      effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits := by
  obtain ⟨_, _, _, _, _, debit, _, reserve, _⟩ := successful layout stackRoom stackLow stackAligned run
  omega

/-- A successful request smaller than the spendable balance leaves spendable SOL. -/
theorem partial_withdrawal {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .ok () t)
    (partialAmount : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat <
      (Transfer.balance s (accPtr input specs 1)).toNat -
        effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits <
      (Transfer.balance t (accPtr input specs 1)).toNat := by
  obtain ⟨_, _, _, _, _, debit, _⟩ := successful layout stackRoom stackLow stackAligned run
  omega

theorem error_frame {s t : SvmState} {input code : UInt64} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .err code t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x  := by
  obtain ⟨nonzero, low, aligned⟩ := workspace_geometry s stackRoom stackLow stackAligned
  have layout' : ValidSerializedInput (workspaceState s) input specs ixLen := workspace_layout layout
  exact WithdrawalAt.error_frame (s := workspaceState s) layout' nonzero low aligned
    ((run_eq input s).symm.trans run)

/-- Regression for supported zero-rent policy: full withdrawal retains one lamport. -/
theorem full_withdrawal_zero_rent {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (stackRoom : 448 < s.stackSp.toNat) (stackLow : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (stackAligned : s.stackSp.toNat % 8 = 0) (run : withdraw input s = .ok () t)
    (zeroRate : s.rent.lamportsPerByteYear = 0)
    (full : (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat =
      (Transfer.balance s (accPtr input specs 1)).toNat - 1) :
    (Transfer.balance t (accPtr input specs 1)).toNat = 1 := by
  have reserve : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits = 1 := by
    simp [effectiveReserve, minimumReserve, zeroRate]
  have exactBalance := full_withdrawal layout stackRoom stackLow stackAligned run
    (by simpa only [reserve] using full)
  simpa only [reserve] using exactBalance

end VaultV1.Proofs.Withdrawal
