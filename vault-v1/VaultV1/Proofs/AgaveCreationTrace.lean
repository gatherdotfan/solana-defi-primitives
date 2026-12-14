import VaultV1.Proofs.AgaveNestedTrace
import VaultV1.Proofs.CreationTrace

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.AgaveCreationTrace

/-! Actual creation genesis for the authoritative nested-runtime abstraction.
The ordinary-key property follows from the real creation signer bytes and the
external transaction-signature verifier's on-curve guarantee. -/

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
  (verifiedCreation : ∀ key ∈ creationSigners, ¬ ConcreteIsOffCurvePda key)

include nondup writable h verifiedCreation

/-- Universal actual creation followed by arbitrarily composed authoritative
caller operations, fallback activity, real Vault calls and enclosing rollback.
Neither an initialized account nor protected initial VM data is assumed. -/
theorem preserves
    {transactionSigners : List Pubkey} {final : Chain} {spent credits : Nat}
    (trace : AgaveNestedTrace.Trace program (b.key ⟨0, by decide⟩) transactionSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) final spent credits) :
    Create.CreatedVault final program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports (b.acct ⟨0, by decide⟩).executable ∧
      0 < (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat ∧
      (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat + spent =
        (b.acct ⟨0, by decide⟩).lamports.toNat + credits ∧
      (0 < spent → ∃ key ∈ transactionSigners,
        key = b.key ⟨3, by decide⟩ ∨ key = b.key ⟨4, by decide⟩ ∨ key = b.key ⟨5, by decide⟩) := by
  obtain ⟨_, created⟩ := Create.public_creation_commit b nondup writable h
  have initialPositive : 0 < ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
      (b.key ⟨0, by decide⟩)).lamports.toNat := by
    rw [created.lamports]
    exact CreationTrace.initial_balance_positive b nondup h
  have aSigned : b.key ⟨3, by decide⟩ ∈ creationSigners :=
    (b.slot_info (i := ⟨3, by decide⟩) (nondup _)).2.2.2.2.2.2.2.1.mp h.preflight.signerA
  have bSigned : b.key ⟨4, by decide⟩ ∈ creationSigners :=
    (b.slot_info (i := ⟨4, by decide⟩) (nondup _)).2.2.2.2.2.2.2.1.mp h.preflight.signerB
  have cSigned : b.key ⟨5, by decide⟩ ∈ creationSigners :=
    (b.slot_info (i := ⟨5, by decide⟩) (nondup _)).2.2.2.2.2.2.2.1.mp h.preflight.signerC
  have ordinary : ∀ key, WithdrawalAuthorization.OriginalKey
      ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
        (b.key ⟨0, by decide⟩)).data key → ¬ ConcreteIsOffCurvePda key := by
    intro key original
    simp only [WithdrawalAuthorization.OriginalKey, created.keyA, created.keyB, created.keyC] at original
    rcases original with a | bb | cc
    · rw [← a]; exact verifiedCreation _ aSigned
    · rw [← bb]; exact verifiedCreation _ bSigned
    · rw [← cc]; exact verifiedCreation _ cSigned
  obtain ⟨updated, lookup, owner, data, executable, positive, ledger, authorized⟩ :=
    AgaveNestedTrace.preserves trace created.lookup created.owner (by rw [created.length]; decide)
      initialPositive ordinary
  have account : final.acctOrEmpty (b.key ⟨0, by decide⟩) = updated := by simp only [Chain.acctOrEmpty, lookup]
  rw [created.lamports] at ledger
  refine ⟨?_, by rwa [account], by rwa [account], ?_⟩
  · refine ⟨by rw [account]; exact lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · rw [account]; exact owner.trans created.owner
    · rw [account, data]; exact created.length
    · rw [account, data]; exact created.discriminator
    · rw [account, data]; exact created.keyA
    · rw [account, data]; exact created.keyB
    · rw [account, data]; exact created.keyC
    · rw [account, data]; exact created.recipient
    · rw [account]; exact executable.trans created.executable
  · intro nonzero
    obtain ⟨key, signed, original⟩ := authorized nonzero
    simp only [WithdrawalAuthorization.OriginalKey, created.keyA, created.keyB, created.keyC] at original
    exact ⟨key, signed, original.elim (fun a => Or.inl a.symm)
      (fun cases => cases.elim (fun bb => Or.inr (Or.inl bb.symm)) (fun cc => Or.inr (Or.inr cc.symm)))⟩

end Creation
end VaultV1.Proofs.AgaveCreationTrace
