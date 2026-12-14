import VaultV1.Proofs.CreationWitness
import VaultV1.Proofs.CreateCommit
import VaultV1.Proofs.CreatedWithdrawal
import VaultV1.Proofs.WithdrawalCommitFrame
import VaultV1.Proofs.VaultLifecycle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.CreationTraceWitness
open CreationWitness

def bundle : TxSlotBundle chain metas signers instruction program 8 :=
  AgaveConstructiveStep.ofBounds bounds (by decide)

theorem bundle_nondup (i : Fin 8) : bundle.nonDup i = true := rfl

theorem bundle_inputs : Create.CreationInputs (Withdrawal.workspacePointer bundle.sPre) ACC_MEM_LO
    (Withdrawal.workspaceState bundle.sPre) (bundle.slotPtr 0) (bundle.slotPtr 1) (bundle.slotPtr 2)
    (bundle.slotPtr 3) (bundle.slotPtr 4) (bundle.slotPtr 5) (bundle.slotPtr 6) (bundle.slotPtr 7)
    ⟨afterAccsPtr ACC_MEM_LO bundle.specs + 8, 2⟩ bundle.progIdPtr 251 255 255 false bundle.specs := by
  simp only [TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.progIdPtr,
    TxSlotBundle.specs, serialized, specs_exact]
  exact inputs

/-- The state after the real public creation transaction, not a separately
constructed initialized account. -/
@[irreducible] def created : Chain := executeChainTxn chain program entrypoint metas signers instruction

theorem created_fields : Create.CreatedVault created program vault custody keyA keyB keyC 10000000000 false := by
  delta created
  have writable : metaIsWritable metas (bundle.key ⟨0, by decide⟩) = true := by decide
  have result := (Create.public_creation_commit bundle bundle_nondup writable bundle_inputs).2
  exact result

/-- The existing initialized-Vault trace theorem has an inhabited genesis
obtained from actual creation, with positive capital and the fixed 144-byte state. -/
theorem initialized_trace_start :
    ∃ initial, created.accts vault = some initial ∧ initial.owner = program ∧
      initial.data.size = 144 ∧ 0 < initial.lamports.toNat := by
  refine ⟨created.acctOrEmpty vault, created_fields.lookup, created_fields.owner,
    created_fields.length, ?_⟩
  rw [created_fields.lamports]
  decide

/-- Every supported finite trace from the actual constructed genesis preserves
all initialized bytes and accounts exactly for withdrawals and external credits. -/
theorem every_supported_trace
    {last : Chain} {spent credits : Nat} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop}
    (trace : WithdrawalTrace.Trace program vault custody isOffCurve isProgPda allowedSigners
      created last spent credits) :
    ∃ final, last.accts vault = some final ∧ final.owner = program ∧
      final.data = (created.acctOrEmpty vault).data ∧ final.data.size = 144 ∧
      final.executable = false ∧ 0 < final.lamports.toNat ∧
      final.lamports.toNat + spent = 10000000000 + credits := by
  have positive : 0 < (created.acctOrEmpty vault).lamports.toNat := by
    rw [created_fields.lamports]
    decide
  obtain ⟨final, lookup, owner, data, size, executable, nonzero, ledger⟩ :=
    WithdrawalTrace.trace_preserves_and_accounts trace created_fields.lookup
      created_fields.owner created_fields.length positive
  refine ⟨final, lookup, owner.trans created_fields.owner, data, size,
    executable.trans created_fields.executable, nonzero, ?_⟩
  rw [created_fields.lamports] at ledger
  exact ledger

private theorem execution_commits (c : Chain) (p : Pubkey) (handler : Ptr → SolanaM Unit)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (post : SvmState)
    (run : handler ACC_MEM_LO (serializeTx c ms sg ix p) = .ok () post) :
    executeChainTxn c p handler ms sg ix = commitTx c ms sg post := by
  simp only [executeChainTxn, run]

theorem created_eq_commit {post : SvmState}
    (run : entrypoint ACC_MEM_LO (serializeTx chain metas signers instruction program) = .ok () post) :
    created = commitTx chain metas signers post := by
  delta created
  exact execution_commits chain program entrypoint metas signers instruction post run

theorem created_other (key : Pubkey) (different : key ≠ vault) :
    created.accts key = chain.accts key := by
  obtain ⟨post, run⟩ := public_creation_succeeds
  have frame := commitTx_readOnly_eq chain metas signers post (k := key)
    (by simp [metaIsWritable, metas, Ne.symm different])
  exact (congrArg (fun c : Chain => c.accts key) (created_eq_commit run)).trans frame

theorem account_of_lookup_eq {c d : Chain} {key : Pubkey}
    (lookup : c.accts key = d.accts key) : c.acctOrEmpty key = d.acctOrEmpty key := by
  unfold Chain.acctOrEmpty
  rw [lookup]

theorem created_other_account (key : Pubkey) (different : key ≠ vault) :
    created.acctOrEmpty key = chain.acctOrEmpty key := by
  exact account_of_lookup_eq (created_other key different)

theorem created_rent : created.rent = chain.rent := by
  obtain ⟨post, run⟩ := public_creation_succeeds
  have same := congrArg Chain.rent (created_eq_commit run)
  exact same


end VaultV1.Proofs.CreationTraceWitness
