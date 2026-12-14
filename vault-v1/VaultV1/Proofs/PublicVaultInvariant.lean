import VaultV1.Proofs.ArbitraryWithdrawal
import VaultV1.Proofs.VaultLifecycle

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.PublicVaultInvariant

/-- Every public instruction preserves an existing initialized Vault's complete
immutable state and positive account balance. Any debit requires an actual
original-key signer. Account lists, writable flags, aliases, and instruction
bytes are unrestricted within the runtime's serialization bounds. -/
theorem effect
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program vault : Pubkey} {old : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : c.accts vault = some old)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat) :
    let next := executeChainTxn c program entrypoint metas signers ix
    ∃ updated, next.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      (updated.lamports.toNat < old.lamports.toNat →
        ∃ authority ∈ signers, WithdrawalAuthorization.OriginalKey old.data authority) := by
  dsimp only
  have oldEq : c.acctOrEmpty vault = old := by simp only [Chain.acctOrEmpty, present]
  change ∃ updated, (match entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
    | .ok () post => commitTx c metas signers post | .err _ _ => c).accts vault = some updated ∧ _
  cases run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
  | err code post => exact ⟨old, present, rfl, rfl, rfl, positive, by omega⟩
  | ok result post =>
    cases result
    obtain creation | withdrawal := WithdrawalNormalization.public_success_shape bounds run
    · obtain ⟨count, create, _⟩ := creation
      have different : ∀ first ∈ metas.head?, vault ≠ first.key := by
        intro first member equal
        cases metas with
        | nil => simp at count
        | cons head rest =>
          have headEq : head = first := Option.some.inj member
          cases headEq
          cases first with
          | mk key writable =>
            dsimp only at equal
            subst key
            exact VaultLifecycle.nonwithdrawal_public_rejects bounds (by intro three; omega)
              (by simpa only [oldEq] using nonempty) run
      have unchanged := CreationNormalization.successful_other_unchanged bounds present different run create
      exact ⟨old, unchanged, rfl, rfl, rfl, positive, by omega⟩
    · obtain ⟨_, withdrawRun, _⟩ := withdrawal
      obtain ⟨b, _, actual⟩ := ArbitraryWithdrawal.successful bounds withdrawRun
      by_cases target : vault = b.key ⟨1, by decide⟩
      · have original : c.acctOrEmpty (b.key ⟨1, by decide⟩) = old := by rw [← target, oldEq]
        refine ⟨_, by simpa only [target] using actual.vaultLookup,
          actual.vaultOwner.trans (congrArg ChainAcct.owner original),
          actual.vaultData.trans (congrArg ChainAcct.data original),
          actual.vaultExecutable.trans (congrArg ChainAcct.executable original), actual.positive, ?_⟩
        intro _
        exact ⟨_, actual.signed, by simpa only [original] using actual.original⟩
      · by_cases receives : vault = b.key ⟨2, by decide⟩
        · have original : c.acctOrEmpty (b.key ⟨2, by decide⟩) = old := by rw [← receives, oldEq]
          have balance := actual.credit
          rw [original] at balance
          refine ⟨_, by simpa only [receives] using actual.recipientLookup,
            actual.recipientOwner.trans (congrArg ChainAcct.owner original),
            actual.recipientData.trans (congrArg ChainAcct.data original),
            actual.recipientExecutable.trans (congrArg ChainAcct.executable original), by omega, ?_⟩
          omega
        · exact ⟨old, actual.others vault old present target receives, rfl, rfl, rfl, positive, by omega⟩

end VaultV1.Proofs.PublicVaultInvariant
