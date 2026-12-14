import VaultV1.Proofs.PublicVaultInvariant

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace
namespace VaultV1.Proofs.GeneralVaultTrace

/-! Persistent top-level trace closure. Same-program edges admit EVERY account
list, writable-flag pattern, duplicate pattern and instruction byte sequence
within real serialization bounds, and execute the actual public entrypoint.
The tracked Vault already exists. External ownership rules apply only to other
programs. Nested/inbound CPI and external-binary verification remain separate.
Absent writable account materialization elsewhere in the database is not
claimed to be absent; every invariant here concerns the existing tracked Vault. -/

/-- Observed debit and credit of one actual transaction. A successful Vault
withdrawal has exactly the requested debit by `ArbitraryWithdrawal.successful`;
other same-program calls can only credit or preserve the tracked account. -/
def debit (before after : Chain) (vault : Pubkey) : Nat :=
  vaultBalance before vault - vaultBalance after vault

def credit (before after : Chain) (vault : Pubkey) : Nat :=
  vaultBalance after vault - vaultBalance before vault

inductive Step (program vault : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) : Chain → Chain → Nat → Nat → Prop where
  | invocation {c : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (bounds : AgaveTxBounds c metas signers ix)
      (signed : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key) :
      Step program vault isOffCurve isProgPda allowedSigners c
        (executeChainTxn c program entrypoint metas signers ix)
        (debit c (executeChainTxn c program entrypoint metas signers ix) vault)
        (credit c (executeChainTxn c program entrypoint metas signers ix) vault)
  | external {c c' : Chain} (externalProgram : Pubkey) (different : externalProgram ≠ program)
      (runtime : AgaveExternalIxStep externalProgram isOffCurve isProgPda allowedSigners c c') :
      Step program vault isOffCurve isProgPda allowedSigners c c' 0 (credit c c' vault)
  | tick {c c' : Chain} (monotone : c.slot.toNat ≤ c'.slot.toNat) (accounts : c'.accts = c.accts) :
      Step program vault isOffCurve isProgPda allowedSigners c c' 0 0

private theorem account_eq (chain : Chain) (key : Pubkey) (account : ChainAcct)
    (lookup : chain.accts key = some account) : chain.acctOrEmpty key = account := by
  simp only [Chain.acctOrEmpty, lookup]

/-- Every permitted edge preserves the complete initialized account. The
same-program branch derives its effect from execution, not an external-owner
assumption and not a constructor premise about desired post-state fields. -/
theorem step_effect
    {program vault : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain} {spent credited : Nat}
    (step : Step program vault isOffCurve isProgPda allowedSigners c c' spent credited)
    {old : ChainAcct} (present : c.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat) :
    ∃ updated, c'.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      updated.lamports.toNat + spent = old.lamports.toNat + credited := by
  cases step with
  | invocation metas signers ix bounds signed =>
    obtain ⟨updated, lookup, ownerSame, dataSame, executable, nonzero, _⟩ :=
      PublicVaultInvariant.effect (program := program) bounds present nonempty positive
    have original : c.acctOrEmpty vault = old := by simp only [Chain.acctOrEmpty, present]
    have final : (executeChainTxn c program entrypoint metas signers ix).acctOrEmpty vault = updated := account_eq _ _ _ lookup
    refine ⟨updated, lookup, ownerSame, dataSame, executable, nonzero, ?_⟩
    simp only [debit, credit, vaultBalance, original, final]
    omega
  | external ext different runtime =>
    obtain ⟨lamports, nondecreasing, lookup⟩ := runtime.ownerRule vault old present
      (by rw [owner]; exact different.symm)
    have original : c.acctOrEmpty vault = old := by simp only [Chain.acctOrEmpty, present]
    have final : c'.acctOrEmpty vault = { old with lamports := lamports } := account_eq _ _ _ lookup
    refine ⟨{ old with lamports := lamports }, lookup, rfl, rfl, rfl, by change 0 < lamports.toNat; omega, ?_⟩
    simp only [credit, vaultBalance, original, final]
    omega
  | tick monotone accounts =>
    exact ⟨old, by rw [accounts]; exact present, rfl, rfl, rfl, positive, by omega⟩

inductive Trace (program vault : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) : Chain → Chain → Nat → Nat → Prop where
  | refl (c : Chain) : Trace program vault isOffCurve isProgPda allowedSigners c c 0 0
  | step {c₀ c₁ c₂ : Chain} {spent credits withdrawn deposited : Nat}
      (prior : Trace program vault isOffCurve isProgPda allowedSigners c₀ c₁ spent credits)
      (next : Step program vault isOffCurve isProgPda allowedSigners c₁ c₂ withdrawn deposited) :
      Trace program vault isOffCurve isProgPda allowedSigners c₀ c₂
        (spent + withdrawn) (credits + deposited)

/-- Arbitrary finite interleavings of all top-level public calls, externally
permitted deposits and account-preserving ticks retain every initialized byte,
owner, executable flag and a positive account balance, with exact accounting. -/
theorem preserves_and_accounts
    {program vault : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {initial final : Chain} {spent credits : Nat}
    (trace : Trace program vault isOffCurve isProgPda allowedSigners initial final spent credits)
    {old : ChainAcct} (present : initial.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat) :
    ∃ updated, final.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      updated.lamports.toNat + spent = old.lamports.toNat + credits := by
  induction trace with
  | refl => exact ⟨old, present, rfl, rfl, rfl, positive, by omega⟩
  | step prior next ih =>
    obtain ⟨middle, lookup, middleOwner, middleData, middleExecutable, middlePositive, ledger⟩ := ih
    obtain ⟨updated, nextLookup, nextOwner, nextData, nextExecutable, nextPositive, delta⟩ :=
      step_effect next lookup (middleOwner.trans owner) (by rwa [middleData]) middlePositive
    exact ⟨updated, nextLookup, nextOwner.trans middleOwner, nextData.trans middleData,
      nextExecutable.trans middleExecutable, nextPositive, by omega⟩

/-- A debit after any such trace still needs one of the ORIGINAL stored keys
in the authenticated current signer set. The invariant is transported from the
actual initial account bytes through the general public trace. -/
theorem debit_uses_original_key
    {program vault : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {initial current : Chain} {spent credits : Nat}
    (trace : Trace program vault isOffCurve isProgPda allowedSigners initial current spent credits)
    {old : ChainAcct} (present : initial.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (bounds : AgaveTxBounds current metas signers ix)
    (decreased : vaultBalance (executeChainTxn current program entrypoint metas signers ix) vault <
      vaultBalance current vault) :
    ∃ authority ∈ signers, WithdrawalAuthorization.OriginalKey old.data authority := by
  obtain ⟨middle, lookup, _, data, _, nonzero, _⟩ :=
    preserves_and_accounts trace present owner nonempty positive
  obtain ⟨updated, nextLookup, _, _, _, _, authorized⟩ :=
    PublicVaultInvariant.effect (program := program) bounds lookup (by rwa [data]) nonzero
  have currentEq : current.acctOrEmpty vault = middle := by simp only [Chain.acctOrEmpty, lookup]
  have nextEq : (executeChainTxn current program entrypoint metas signers ix).acctOrEmpty vault = updated := account_eq _ _ _ nextLookup
  simp only [vaultBalance, currentEq, nextEq] at decreased
  simpa only [data] using authorized decreased

end VaultV1.Proofs.GeneralVaultTrace
