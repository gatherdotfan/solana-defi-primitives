import VaultV1.Proofs.CreationTraceWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.WithdrawalLifecycleWitness
open CreationWitness CreationTraceWitness
open WithdrawalTrace

/-- The actual public transaction after the constructed creation. -/
@[irreducible] def afterPartial : Chain := executeChainTxn created program entrypoint
  (withdrawalMetas keyA vault custody) [keyA] withdrawalInstruction

private theorem execution_commits (c : Chain) (p : Pubkey) (handler : Ptr → SolanaM Unit)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (post : SvmState)
    (run : handler ACC_MEM_LO (serializeTx c ms sg ix p) = .ok () post) :
    executeChainTxn c p handler ms sg ix = commitTx c ms sg post := by
  simp only [executeChainTxn, run]

theorem partial_eq_commit {post : SvmState}
    (run : entrypoint ACC_MEM_LO (serializeTx created (withdrawalMetas keyA vault custody)
      [keyA] withdrawalInstruction program) = .ok () post) :
    afterPartial = commitTx created (withdrawalMetas keyA vault custody) [keyA] post := by
  delta afterPartial
  exact execution_commits created program entrypoint _ _ _ post run

theorem partial_fields : Create.CreatedVault afterPartial program vault custody keyA keyB keyC 9000000000 false := by
  obtain ⟨post, run, publicRun⟩ := partial_withdrawal_succeeds
  rw [partial_eq_commit publicRun]
  exact (CreatedWithdrawal.committed_preserves_created (amount := 1000000000) created_fields withdrawal_setup run).1

theorem partial_recipient_data : (afterPartial.acctOrEmpty custody).data = (chain.acctOrEmpty custody).data := by
  obtain ⟨post, run, publicRun⟩ := partial_withdrawal_succeeds
  rw [partial_eq_commit publicRun]
  exact (WithdrawalCommitFrame.recipient_commit withdrawal_setup run).2.2.1.trans
    (congrArg ChainAcct.data (created_other_account custody (by decide)))

theorem partial_recipient_balance : (afterPartial.acctOrEmpty custody).lamports.toNat = 1001000000 := by
  obtain ⟨post, run, publicRun⟩ := partial_withdrawal_succeeds
  have ledger := WithdrawalCommitFrame.persistent_conservation withdrawal_setup run
  dsimp only at ledger
  rw [← partial_eq_commit publicRun, partial_fields.lamports, created_fields.lamports,
    created_other_account custody (by decide)] at ledger
  change 9000000000 + (afterPartial.acctOrEmpty custody).lamports.toNat = 10000000000 + 1000000 at ledger
  omega

theorem partial_authority : afterPartial.acctOrEmpty keyA = chain.acctOrEmpty keyA := by
  obtain ⟨post, _, publicRun⟩ := partial_withdrawal_succeeds
  have unchanged := WithdrawalCommitFrame.other_account_unchanged created keyA vault custody [keyA]
    post keyA (by decide) (by decide)
  rw [← partial_eq_commit publicRun] at unchanged
  have accounts : afterPartial.acctOrEmpty keyA = created.acctOrEmpty keyA := account_of_lookup_eq unchanged
  exact accounts.trans (created_other_account keyA (by decide))

private theorem commit_rent (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (post : SvmState) :
    (commitTx c ms sg post).rent = c.rent := rfl

theorem partial_rent : afterPartial.rent = chain.rent := by
  obtain ⟨post, _, publicRun⟩ := partial_withdrawal_succeeds
  have same := congrArg Chain.rent (partial_eq_commit publicRun)
  exact (same.trans (commit_rent created (withdrawalMetas keyA vault custody) [keyA] post)).trans created_rent

def fullAmount : UInt64 := 8998106880

def fullInstruction : ByteArray := TxBuilderAuto.mkIxU8U64 1 fullAmount

theorem full_setup (sg : List Pubkey) : Setup afterPartial program keyA vault custody sg fullInstruction := by
  apply withdrawal_setup_for
  · rw [partial_authority]; decide
  · exact partial_fields.length
  · rw [partial_recipient_data]; decide

/-- After a real partial withdrawal, withdrawing the entire remaining spendable
balance executes successfully, leaving only the positive account reserve. -/
theorem full_withdrawal_succeeds :
    ∃ post, withdraw ACC_MEM_LO (serializeTx afterPartial (withdrawalMetas keyA vault custody)
        [keyA] fullInstruction program) = .ok () post ∧
      entrypoint ACC_MEM_LO (serializeTx afterPartial (withdrawalMetas keyA vault custody)
        [keyA] fullInstruction program) = .ok () post := by
  apply CreatedWithdrawal.public_succeeds fullAmount partial_fields (full_setup [keyA])
  · simp
  · exact Or.inl rfl
  · rw [partial_rent]; unfold SupportedRent; decide
  · decide
  · rw [partial_rent]; decide
  · rw [partial_recipient_balance]; decide

/-- Actual second execution and commit, with all original identities retained. -/
@[irreducible] def emptied : Chain := executeChainTxn afterPartial program entrypoint
  (withdrawalMetas keyA vault custody) [keyA] fullInstruction

theorem emptied_eq_commit {post : SvmState}
    (run : entrypoint ACC_MEM_LO (serializeTx afterPartial (withdrawalMetas keyA vault custody)
      [keyA] fullInstruction program) = .ok () post) :
    emptied = commitTx afterPartial (withdrawalMetas keyA vault custody) [keyA] post := by
  delta emptied
  exact execution_commits afterPartial program entrypoint _ _ _ post run

theorem emptied_fields : Create.CreatedVault emptied program vault custody keyA keyB keyC 1893120 false := by
  obtain ⟨post, run, publicRun⟩ := full_withdrawal_succeeds
  rw [emptied_eq_commit publicRun]
  exact (CreatedWithdrawal.committed_preserves_created (amount := fullAmount) partial_fields (full_setup [keyA]) run).1

/-- Full withdrawal means all spendable lamports: the exact storage reserve
remains, rather than closing or emptying the persistent account. -/
theorem emptied_balance_is_reserve :
    (emptied.acctOrEmpty vault).lamports.toNat =
      effectiveReserve chain.rent.lamportsPerByteYear chain.rent.exemptionThresholdBits ∧
    0 < (emptied.acctOrEmpty vault).lamports.toNat := by
  rw [emptied_fields.lamports]
  decide

/-- The same real public withdrawal with no original signature rolls the
complete persistent account database back to its pre-transaction state. -/
theorem unauthorized_rolls_back :
    executeChainTxn afterPartial program entrypoint (withdrawalMetas keyA vault custody) [] fullInstruction = afterPartial := by
  apply WithdrawalAuthorization.no_original_signer_public_rolls_back (full_setup [])
  simp

end VaultV1.Proofs.WithdrawalLifecycleWitness
