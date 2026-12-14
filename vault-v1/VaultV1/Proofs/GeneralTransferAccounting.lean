import VaultV1.Proofs.GeneralVaultTrace

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace
namespace VaultV1.Proofs.GeneralTransferAccounting

/-- The general trace's observed counters equal the exact requested transfer,
including a zero request. Thus trace accounting is connected to the operational
withdrawal equations rather than only to an arithmetic balance identity. -/
theorem persistent_counters {before after : Chain} {authority vault recipient : Pubkey}
    {signers : List Pubkey} {amount : Nat}
    (effect : ArbitraryWithdrawal.PersistentEffect before after authority vault recipient signers amount) :
    GeneralVaultTrace.debit before after vault = amount ∧
      GeneralVaultTrace.credit before after vault = 0 ∧
      GeneralVaultTrace.credit before after recipient = amount ∧
      GeneralVaultTrace.debit before after recipient = 0 ∧
      vaultBalance after vault + vaultBalance after recipient =
        vaultBalance before vault + vaultBalance before recipient := by
  have debit := effect.debit
  have credit := effect.credit
  simp only [GeneralVaultTrace.debit, GeneralVaultTrace.credit, vaultBalance]
  omega

private theorem execution_commits (c : Chain) (program : Pubkey) (handler : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (post : SvmState)
    (run : handler ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    executeChainTxn c program handler metas signers ix = commitTx c metas signers post := by
  simp only [executeChainTxn, run]

/-- Any successful public three-account invocation derives its normalized
bundle, exact requested debit and exact recipient credit in the general trace.
No successful validation or desired balance effect is supplied as a premise. -/
theorem public_counters {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (count : metas.length = 3)
    (run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix program 3,
      GeneralVaultTrace.debit c (executeChainTxn c program entrypoint metas signers ix)
        (b.key ⟨1, by decide⟩) =
        (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat ∧
      GeneralVaultTrace.credit c (executeChainTxn c program entrypoint metas signers ix)
        (b.key ⟨2, by decide⟩) =
        (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat := by
  obtain creation | withdrawal := WithdrawalNormalization.public_success_shape bounds run
  · omega
  · obtain ⟨b, _, effect⟩ := ArbitraryWithdrawal.successful bounds withdrawal.2.1
    have counters := persistent_counters effect
    rw [execution_commits _ _ _ _ _ _ _ run]
    exact ⟨b, counters.1, counters.2.2.1⟩

end VaultV1.Proofs.GeneralTransferAccounting
