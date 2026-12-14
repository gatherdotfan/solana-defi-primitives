import VaultV1.Proofs.CreateCommit
import VaultV1.Proofs.WithdrawalAuthorization

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace
namespace VaultV1.Proofs.CreationTrace

/-! Universal creation-to-trace composition. The initial account is constructed
by the actual public creation program and committed by the runtime. Supported
edges are the existing `WithdrawalTrace.Trace` relation: actual withdrawals,
rejections, ownership-constrained external effects, and account-preserving ticks.
This does not quantify over arbitrary same-program transactions or inbound CPI
execution; those require their own operational framing theorems. -/

private theorem positive_of_funding (s : SvmState) (p : Ptr) (balance rate threshold : UInt64)
    (funded : effectiveReserve rate threshold ≤ (s.readU64 p).toNat)
    (same : s.readU64 p = balance) : 0 < balance.toNat := by
  have positive := Nat.lt_of_lt_of_le (effectiveReserve_positive rate threshold) funded
  rw [same] at positive
  exact positive

private theorem workspace_rent (s : SvmState) : (Withdrawal.workspaceState s).rent = s.rent := rfl
private theorem workspace_word (s : SvmState) (p : Ptr) :
    (Withdrawal.workspaceState s).readU64 p = s.readU64 p := rfl

section Creation
variable {c : Chain} {metas : List TxAccMeta} {creationSigners : List Pubkey}
  {instruction : ByteArray} {program : Pubkey}
  {multisigBump custodyBump vaultBump : UInt8} {originalSigner : Bool}
  (b : TxSlotBundle c metas creationSigners instruction program 8)
  (nondup : ∀ i, b.nonDup i = true)
  (writable : metaIsWritable metas (b.key ⟨0, by decide⟩) = true)
  (h : Create.CreationInputs (Withdrawal.workspacePointer b.sPre) ACC_MEM_LO
    (Withdrawal.workspaceState b.sPre) (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
    (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) (b.slotPtr 7)
    ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, 2⟩ b.progIdPtr
    multisigBump custodyBump vaultBump originalSigner b.specs)

include nondup h

/-- Funding and the real rent reserve force the original retained balance to
be positive. Positivity is derived before invoking any trace theorem. -/

theorem initial_balance_positive : 0 < (b.acct ⟨0, by decide⟩).lamports.toNat := by
  have funded := h.funded
  rw [workspace_rent, workspace_word] at funded
  have original := (b.slot_info (nondup ⟨0, by decide⟩)).2.2.2.2.2.1
  dsimp only at original
  exact positive_of_funding b.sPre (b.slotPtr 0 + ABI.accLamportsOffset)
    (b.acct ⟨0, by decide⟩).lamports _ _ funded original

include writable

/-- Any eligible input constructs a public creation and an authenticated,
positive persistent genesis for the supported trace relation. -/
theorem starts_supported_trace (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    (∃ post, entrypoint ACC_MEM_LO b.sPre = .ok () post) ∧
    Create.CreatedVault (executeChainTxn c program entrypoint metas creationSigners instruction)
      program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (b.acct ⟨0, by decide⟩).lamports (b.acct ⟨0, by decide⟩).executable ∧
    0 < ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
      (b.key ⟨0, by decide⟩)).lamports.toNat ∧
    Trace program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩) isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction)
      (executeChainTxn c program entrypoint metas creationSigners instruction) 0 0 := by
  obtain ⟨run, created⟩ := Create.public_creation_commit b nondup writable h
  have positive : 0 < ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
      (b.key ⟨0, by decide⟩)).lamports.toNat := by
    rw [created.lamports]
    exact initial_balance_positive b nondup h
  exact ⟨run, created, positive, Trace.refl _⟩

/-- Every supported finite trace beginning at actual creation preserves the
entire original data buffer, identities and positive account existence. The
ledger is exact over natural numbers: final balance + withdrawals = initial
balance + observed deposits. No initialized account or invariant is a premise. -/
theorem preserves_fields_and_accounts
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {cN : Chain} {spent credits : Nat}
    (trace : Trace program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) cN spent credits) :
    Create.CreatedVault cN program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (cN.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports (b.acct ⟨0, by decide⟩).executable ∧
    (cN.acctOrEmpty (b.key ⟨0, by decide⟩)).data =
      ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
        (b.key ⟨0, by decide⟩)).data ∧
    0 < (cN.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat ∧
    (cN.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat + spent =
      (b.acct ⟨0, by decide⟩).lamports.toNat + credits := by
  obtain ⟨_, created, positive, _⟩ := starts_supported_trace b nondup writable h isOffCurve isProgPda allowedSigners
  obtain ⟨final, lookup, owner, data, size, executable, retained, ledger⟩ :=
    trace_preserves_and_accounts trace created.lookup created.owner created.length positive
  have account : cN.acctOrEmpty (b.key ⟨0, by decide⟩) = final := by
    simp only [Chain.acctOrEmpty, lookup]
  rw [created.lamports] at ledger
  refine ⟨?_, by rw [account]; exact data, by rw [account]; exact retained, by rw [account]; exact ledger⟩
  refine ⟨by rw [account]; exact lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [account]; exact owner.trans created.owner
  · rw [account]; exact size
  · rw [account, data]; exact created.discriminator
  · rw [account, data]; exact created.keyA
  · rw [account, data]; exact created.keyB
  · rw [account, data]; exact created.keyC
  · rw [account, data]; exact created.recipient
  · rw [account]; exact executable.trans created.executable

/-- After arbitrary supported traces from any eligible creation, every actual
successful public withdrawal is signed by one of the ORIGINAL three creation
keys and pays the ORIGINAL fixed recipient. -/
theorem successful_withdrawal_uses_original_keys
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {cN : Chain} {spent credits : Nat} {authority : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (trace : Trace program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) cN spent credits)
    (setup : Setup cN program authority (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩) signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx cN
      (withdrawalMetas authority (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)) signers ix program) = .ok () post) :
    authority ∈ signers ∧
      (authority = b.key ⟨3, by decide⟩ ∨ authority = b.key ⟨4, by decide⟩ ∨ authority = b.key ⟨5, by decide⟩) ∧
      byteArrayReadPubkey (cN.acctOrEmpty (b.key ⟨0, by decide⟩)).data 104 = b.key ⟨1, by decide⟩ := by
  have created := (preserves_fields_and_accounts b nondup writable h trace).1
  obtain ⟨signed, original, recipient⟩ := WithdrawalAuthorization.public_successful setup run
  unfold WithdrawalAuthorization.OriginalKey at original
  rw [created.keyA, created.keyB, created.keyC] at original
  exact ⟨signed, original.elim (fun a => Or.inl a.symm)
    (fun rest => rest.elim (fun a => Or.inr (Or.inl a.symm)) (fun a => Or.inr (Or.inr a.symm))), recipient⟩

/-- An attempted public withdrawal with no original creation key among its
signers rolls back after every supported trace, including malformed requests. -/
theorem no_original_signer_rolls_back
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {cN : Chain} {spent credits : Nat} {authority : Pubkey}
    {signers : List Pubkey} {ix : ByteArray}
    (trace : Trace program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) cN spent credits)
    (setup : Setup cN program authority (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩) signers ix)
    (absent : ∀ key ∈ signers, key ≠ b.key ⟨3, by decide⟩ ∧ key ≠ b.key ⟨4, by decide⟩ ∧ key ≠ b.key ⟨5, by decide⟩) :
    executeChainTxn cN program entrypoint
      (withdrawalMetas authority (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)) signers ix = cN := by
  have created := (preserves_fields_and_accounts b nondup writable h trace).1
  apply WithdrawalAuthorization.no_original_signer_public_rolls_back setup
  intro key signed original
  unfold WithdrawalAuthorization.OriginalKey at original
  rw [created.keyA, created.keyB, created.keyC] at original
  have missing := absent key signed
  rcases original with a | b' | cc
  · exact missing.1 a.symm
  · exact missing.2.1 b'.symm
  · exact missing.2.2 cc.symm

end Creation
end VaultV1.Proofs.CreationTrace
