import VaultV1.Withdraw
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.Transfer

/-! These theorems concern the actual `transferWithReserve` helper. They do not
claim authorization, correct rent derivation, dispatcher coverage, or compiled
artifact refinement. The geometry premises describe distinct valid runtime
lamport words; the complete handler must discharge them from account parsing. -/

abbrev lamportPtr (account : AccountView) : Ptr := account + ABI.accLamportsOffset

abbrev balance (s : SvmState) (account : AccountView) : UInt64 :=
  s.readU64 (lamportPtr account)

/-- Exact operational semantics, including every rejection branch, of the real helper. -/
theorem run_eq (vault recipient : AccountView) (amount reserve : UInt64) (s : SvmState) :
    transferWithReserve vault recipient amount reserve s =
      if balance s vault >= amount then
        if balance s vault - amount >= reserve then
          if balance s vault - amount > 0 then
            if balance s recipient + amount >= balance s recipient then
              .ok () ((s.writeU64 (lamportPtr vault) (balance s vault - amount)).writeU64
                (lamportPtr recipient) (balance s recipient + amount))
            else .err Err.arithmeticOverflow s
          else .err Err.insufficientFunds s
        else .err Err.insufficientFunds s
      else .err Err.insufficientFunds s := by
  by_cases enough : balance s vault >= amount
  all_goals by_cases storage : balance s vault - amount >= reserve
  all_goals by_cases positive : balance s vault - amount > 0
  all_goals by_cases room : balance s recipient + amount >= balance s recipient
  all_goals
    dsimp only [balance, lamportPtr] at enough storage positive room
    simp [transferWithReserve, balance, lamportPtr, AccountView.lamports,
      AccountView.setLamports, checkedSub64, checkedAdd64, SolanaM.require,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail, rawLoadU64, rawStoreU64,
      enough, storage, positive, room]

/-- Success is equivalent to the actual checks and exactly the two balance writes. -/
theorem ok_iff (vault recipient : AccountView) (amount reserve : UInt64) (s t : SvmState) :
    transferWithReserve vault recipient amount reserve s = .ok () t ↔
      amount <= balance s vault ∧
      reserve <= balance s vault - amount ∧
      0 < balance s vault - amount ∧
      balance s recipient <= balance s recipient + amount ∧
      t = (s.writeU64 (lamportPtr vault) (balance s vault - amount)).writeU64
        (lamportPtr recipient) (balance s recipient + amount) := by
  rw [run_eq]
  by_cases enough : amount <= balance s vault
  · by_cases storage : reserve <= balance s vault - amount
    · by_cases positive : 0 < balance s vault - amount
      · by_cases room : balance s recipient <= balance s recipient + amount
        · simp [enough, storage, positive, room, eq_comm]
        · simp [enough, storage, positive, room]
      · simp [enough, storage, positive]
    · simp [enough, storage]
  · simp [enough]

/-- Exact debit and credit in unbounded natural-number arithmetic; no modular conservation claim. -/
theorem exact_balances {vault recipient : AccountView} {amount reserve : UInt64} {s t : SvmState}
    (vaultBound : (lamportPtr vault).toNat + 8 <= 2 ^ 64)
    (recipientBound : (lamportPtr recipient).toNat + 8 <= 2 ^ 64)
    (separate : spansDisjoint (lamportPtr vault) 8 (lamportPtr recipient) 8)
    (run : transferWithReserve vault recipient amount reserve s = .ok () t) :
    (balance t vault).toNat + amount.toNat = (balance s vault).toNat ∧
      (balance t recipient).toNat = (balance s recipient).toNat + amount.toNat := by
  obtain ⟨enough, _, _, room, rfl⟩ := (ok_iff ..).mp run
  have enoughNat := UInt64.le_iff_toNat_le.mp enough
  have roomNat := (u64_add_ge_self_iff _ _).mp room
  unfold balance
  rw [readU64_writeU64_disjoint_span _ _ _ _ recipientBound vaultBound separate.symm,
    SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_same,
    u64_sub_toNat_noWrap enoughNat, u64_add_toNat_noWrap roomNat]
  exact ⟨Nat.sub_add_cancel enoughNat, rfl⟩

/-- Successful transfer conserves the two balances as natural numbers. -/
theorem conserves {vault recipient : AccountView} {amount reserve : UInt64} {s t : SvmState}
    (vaultBound : (lamportPtr vault).toNat + 8 <= 2 ^ 64)
    (recipientBound : (lamportPtr recipient).toNat + 8 <= 2 ^ 64)
    (separate : spansDisjoint (lamportPtr vault) 8 (lamportPtr recipient) 8)
    (run : transferWithReserve vault recipient amount reserve s = .ok () t) :
    (balance t vault).toNat + (balance t recipient).toNat =
      (balance s vault).toNat + (balance s recipient).toNat := by
  obtain ⟨debit, credit⟩ := exact_balances vaultBound recipientBound separate run
  omega

/-- Success preserves the supplied reserve and leaves a strictly positive account balance. -/
theorem reserve_and_nonzero {vault recipient : AccountView} {amount reserve : UInt64}
    {s t : SvmState}
    (vaultBound : (lamportPtr vault).toNat + 8 <= 2 ^ 64)
    (recipientBound : (lamportPtr recipient).toNat + 8 <= 2 ^ 64)
    (separate : spansDisjoint (lamportPtr vault) 8 (lamportPtr recipient) 8)
    (run : transferWithReserve vault recipient amount reserve s = .ok () t) :
    reserve.toNat <= (balance t vault).toNat ∧ 0 < (balance t vault).toNat := by
  obtain ⟨_, storage, positive, _, rfl⟩ := (ok_iff ..).mp run
  unfold balance
  rw [readU64_writeU64_disjoint_span _ _ _ _ recipientBound vaultBound separate.symm,
    SvmState.readU64_writeU64_same]
  exact ⟨UInt64.le_iff_toNat_le.mp storage, UInt64.lt_iff_toNat_lt.mp positive⟩

/-- Every byte outside the two lamport words is unchanged. -/
theorem frame {vault recipient : AccountView} {amount reserve : UInt64} {s t : SvmState}
    (vaultBound : (lamportPtr vault).toNat + 8 <= 2 ^ 64)
    (recipientBound : (lamportPtr recipient).toNat + 8 <= 2 ^ 64)
    (run : transferWithReserve vault recipient amount reserve s = .ok () t)
    (address : Ptr)
    (outsideVault : ¬ inSpan (lamportPtr vault) 8 address)
    (outsideRecipient : ¬ inSpan (lamportPtr recipient) 8 address) :
    t.mem address = s.mem address := by
  obtain ⟨_, _, _, _, rfl⟩ := (ok_iff ..).mp run
  rw [mem_writeU64_outside_span _ _ _ _ recipientBound outsideRecipient,
    mem_writeU64_outside_span _ _ _ _ vaultBound outsideVault]

/-- Frequently used metadata projections are unchanged. -/
theorem metadata {vault recipient : AccountView} {amount reserve : UInt64} {s t : SvmState}
    (run : transferWithReserve vault recipient amount reserve s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.rent = s.rent ∧ t.callerProgramId = s.callerProgramId ∧
      t.cpiTrace = s.cpiTrace ∧ t.slot = s.slot := by
  obtain ⟨_, _, _, _, rfl⟩ := (ok_iff ..).mp run
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Replacing final memory by original memory recovers the complete original runtime state. -/
theorem metadata_frame {vault recipient : AccountView} {amount reserve : UInt64} {s t : SvmState}
    (run : transferWithReserve vault recipient amount reserve s = .ok () t) :
    { t with mem := s.mem } = s := by
  obtain ⟨_, _, _, _, rfl⟩ := (ok_iff ..).mp run
  rfl

/-- Constructive success from explicit numerical preconditions, with an exact final state. -/
theorem succeeds (vault recipient : AccountView) (amount reserve : UInt64) (s : SvmState)
    (enough : amount.toNat <= (balance s vault).toNat)
    (storage : reserve.toNat <= (balance s vault).toNat - amount.toNat)
    (positive : 0 < (balance s vault).toNat - amount.toNat)
    (room : (balance s recipient).toNat + amount.toNat < 2 ^ 64) :
    transferWithReserve vault recipient amount reserve s =
      .ok () ((s.writeU64 (lamportPtr vault) (balance s vault - amount)).writeU64
        (lamportPtr recipient) (balance s recipient + amount)) := by
  apply (ok_iff ..).mpr
  refine ⟨UInt64.le_iff_toNat_le.mpr enough, ?_, ?_, (u64_add_ge_self_iff _ _).mpr room, rfl⟩
  · apply UInt64.le_iff_toNat_le.mpr
    rwa [u64_sub_toNat_noWrap enough]
  · apply UInt64.lt_iff_toNat_lt.mpr
    simpa only [UInt64.toNat_zero, u64_sub_toNat_noWrap enough] using positive

/-- Every error occurs before either persistent write; no rollback assumption is needed here. -/
theorem error_unchanged {vault recipient : AccountView} {amount reserve code : UInt64}
    {s t : SvmState}
    (run : transferWithReserve vault recipient amount reserve s = .err code t) : t = s := by
  rw [run_eq] at run
  split at run
  · split at run
    · split at run
      · split at run
        · cases run
        · cases run
          rfl
      · cases run
        rfl
    · cases run
      rfl
  · cases run
    rfl

/-- Spending more than the Vault balance fails without changing state. -/
theorem rejects_underflow (vault recipient : AccountView) (amount reserve : UInt64) (s : SvmState)
    (tooMuch : (balance s vault).toNat < amount.toNat) :
    transferWithReserve vault recipient amount reserve s = .err Err.insufficientFunds s := by
  have insufficient : ¬ amount <= balance s vault := by
    intro enough
    have := UInt64.le_iff_toNat_le.mp enough
    omega
  simp [run_eq, insufficient]

/-- An exact balance-draining request is rejected even when the supplied reserve is zero. -/
theorem rejects_closure (vault recipient : AccountView) (reserve : UInt64) (s : SvmState) :
    transferWithReserve vault recipient (balance s vault) reserve s =
      .err Err.insufficientFunds s := by
  simp [run_eq]

/-- A request that has enough total funds but would consume the reserve is rejected. -/
theorem rejects_reserve (vault recipient : AccountView) (amount reserve : UInt64) (s : SvmState)
    (enough : amount.toNat <= (balance s vault).toNat)
    (tooLow : (balance s vault).toNat - amount.toNat < reserve.toNat) :
    transferWithReserve vault recipient amount reserve s = .err Err.insufficientFunds s := by
  have enoughWord : amount <= balance s vault := UInt64.le_iff_toNat_le.mpr enough
  have insufficient : ¬ reserve <= balance s vault - amount := by
    intro storage
    have storageNat := UInt64.le_iff_toNat_le.mp storage
    rw [u64_sub_toNat_noWrap enough] at storageNat
    omega
  simp [run_eq, enoughWord, insufficient]

/-- Recipient overflow is rejected before the Vault is debited. -/
theorem rejects_recipient_overflow
    (vault recipient : AccountView) (amount reserve : UInt64) (s : SvmState)
    (enough : amount.toNat <= (balance s vault).toNat)
    (storage : reserve.toNat <= (balance s vault).toNat - amount.toNat)
    (positive : 0 < (balance s vault).toNat - amount.toNat)
    (overflow : 2 ^ 64 <= (balance s recipient).toNat + amount.toNat) :
    transferWithReserve vault recipient amount reserve s = .err Err.arithmeticOverflow s := by
  have enoughWord : amount <= balance s vault := UInt64.le_iff_toNat_le.mpr enough
  have storageWord : reserve <= balance s vault - amount := by
    apply UInt64.le_iff_toNat_le.mpr
    rwa [u64_sub_toNat_noWrap enough]
  have positiveWord : 0 < balance s vault - amount := by
    apply UInt64.lt_iff_toNat_lt.mpr
    simpa only [UInt64.toNat_zero, u64_sub_toNat_noWrap enough] using positive
  have noRoom : ¬ balance s recipient <= balance s recipient + amount := by
    intro room
    have := (u64_add_ge_self_iff _ _).mp room
    omega
  simp [run_eq, enoughWord, storageWord, positiveWord, noRoom]

/-- A zero transfer is accepted when the Vault is positive and meets its reserve. -/
theorem zero_succeeds (vault recipient : AccountView) (reserve : UInt64) (s : SvmState)
    (storage : reserve.toNat <= (balance s vault).toNat)
    (positive : 0 < (balance s vault).toNat) :
    ∃ t, transferWithReserve vault recipient 0 reserve s = .ok () t := by
  refine ⟨_, succeeds vault recipient 0 reserve s (by simp) ?_ ?_ ?_⟩
  · simpa using storage
  · simpa using positive
  · simpa using (balance s recipient).toNat_lt

end VaultV1.Proofs.Transfer
