import VaultV1.Proofs.WithdrawalCommitFrame

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace VaultV1.Proofs.WithdrawalCommitFrame

namespace VaultV1.Proofs.OtherVaultFrame

/-!
Additional per-Vault trace leaves for the real public serialize/run/commit path.
A tracked account may be the recipient of another Vault's withdrawal: this is a
credit, and must not be excluded by an assumed destination/owner restriction.

These lemmas do not assert exhaustive trace classification. They cover arbitrary
calls when the tracked account is absent/read-only, and canonical three-account
calls targeting another Vault. Writable non-target accounts in arbitrary
creation account lists and nested CPI execution require separate composition.
-/

/-- Any public invocation preserves an absent/read-only tracked account, for
all opcodes, argument counts and successful or failed handler outcomes. -/
theorem public_readonly_unchanged (c : Chain) (program : Pubkey)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (tracked : Pubkey)
    (readonly : metaIsWritable metas tracked = false) :
    (executeChainTxn c program entrypoint metas signers ix).accts tracked = c.accts tracked := by
  unfold executeChainTxn
  dsimp only
  cases run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
  | err code post => rfl
  | ok result post =>
    cases result
    exact commitTx_readOnly_eq c metas signers post readonly

/-- Successful withdrawal from a different Vault preserves the tracked account's
complete immutable state and can only credit its balance. The credit is derived
from the actual transfer when the tracked account is its fixed recipient. -/
theorem other_withdrawal_effect
    {c : Chain} {program authority target recipient tracked : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState} {old : ChainAcct}
    (setup : Setup c program authority target recipient signers ix)
    (different : tracked ≠ target) (present : c.accts tracked = some old)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority target recipient)
      signers ix program) = .ok () post) :
    let next := commitTx c (withdrawalMetas authority target recipient) signers post
    ∃ updated, next.accts tracked = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      updated.lamports.toNat = old.lamports.toNat +
        (if tracked = recipient then requestedAmount c program authority target recipient signers ix else 0) := by
  dsimp only
  by_cases receives : tracked = recipient
  · subst tracked
    obtain ⟨lookup, owner, data, executable, balance⟩ := recipient_commit setup run
    have original : c.acctOrEmpty recipient = old := by simp only [Chain.acctOrEmpty, present]
    rw [original] at owner data executable balance
    exact ⟨_, lookup, owner, data, executable, by simpa only [ite_true] using balance⟩
  · have unchanged := other_account_unchanged c authority target recipient signers post tracked different receives
    refine ⟨old, unchanged.trans present, rfl, rfl, rfl, ?_⟩
    simp only [receives, ite_false, Nat.add_zero]

/-- All public calls using the three-account withdrawal ABI and targeting another
Vault preserve tracked state and cannot debit it. Unknown/malformed instructions
and all rejected calls roll back. The credit is an observed difference derived
from execution, never an assumed delta. -/
theorem other_public_call_effect
    {c : Chain} {program authority target recipient tracked : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {old : ChainAcct}
    (setup : Setup c program authority target recipient signers ix)
    (different : tracked ≠ target) (present : c.accts tracked = some old) :
    let next := executeChainTxn c program entrypoint (withdrawalMetas authority target recipient) signers ix
    ∃ updated, next.accts tracked = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      old.lamports.toNat ≤ updated.lamports.toNat ∧
      updated.lamports.toNat = old.lamports.toNat + (vaultBalance next tracked - vaultBalance c tracked) := by
  dsimp only
  unfold executeChainTxn
  dsimp only
  cases run : entrypoint ACC_MEM_LO
      (serializeTx c (withdrawalMetas authority target recipient) signers ix program) with
  | err code post =>
    refine ⟨old, present, rfl, rfl, rfl, Nat.le_refl _, ?_⟩
    simp only [Nat.sub_self, Nat.add_zero]
  | ok result post =>
    cases result
    have withdrawal := public_run_is_withdrawal setup run
    obtain ⟨updated, lookup, owner, data, executable, balance⟩ :=
      other_withdrawal_effect setup different present withdrawal
    have original : c.acctOrEmpty tracked = old := by simp only [Chain.acctOrEmpty, present]
    have final : (commitTx c (withdrawalMetas authority target recipient) signers post).acctOrEmpty tracked = updated := by
      simp only [Chain.acctOrEmpty, lookup]
    refine ⟨updated, lookup, owner, data, executable, by omega, ?_⟩
    simp only [vaultBalance, original, final]
    omega

/-- An already-initialized tracked Vault remains nonempty after any of these
other-Vault calls; both its entire data buffer and all other account fields are
preserved, with only a possible nonnegative balance credit. -/
theorem other_public_call_preserves_initialized
    {c : Chain} {program authority target recipient tracked : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {old : ChainAcct}
    (setup : Setup c program authority target recipient signers ix)
    (different : tracked ≠ target) (present : c.accts tracked = some old)
    (owned : old.owner = program) (size : old.data.size = 144) (positive : 0 < old.lamports.toNat) :
    let next := executeChainTxn c program entrypoint (withdrawalMetas authority target recipient) signers ix
    ∃ updated, next.accts tracked = some updated ∧ updated.owner = program ∧
      updated.data = old.data ∧ updated.data.size = 144 ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧ old.lamports.toNat ≤ updated.lamports.toNat := by
  obtain ⟨updated, lookup, owner, data, executable, monotone, _⟩ :=
    other_public_call_effect setup different present
  exact ⟨updated, lookup, owner.trans owned, data, by rw [data]; exact size,
    executable, by omega, monotone⟩

end VaultV1.Proofs.OtherVaultFrame
