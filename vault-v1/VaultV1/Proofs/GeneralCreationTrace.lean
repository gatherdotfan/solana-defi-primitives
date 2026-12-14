import VaultV1.Proofs.GeneralVaultTrace
import VaultV1.Proofs.CreationTrace

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.GeneralVaultTrace
namespace VaultV1.Proofs.GeneralCreationTrace

/-! Universal actual-creation genesis for the exhaustive top-level same-program
trace. Eligibility premises describe original input bytes and runtime geometry;
creation success, initialized fields and positive balance are all derived. -/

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

include nondup writable h

/-- Every eligible real creation starts the fully general top-level trace.
All public account lists and instruction bytes are admitted by its edges. -/
theorem preserves_fields_and_accounts
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {cN : Chain} {spent credits : Nat}
    (trace : Trace program (b.key ⟨0, by decide⟩)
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
  obtain ⟨_, created, positive, _⟩ := CreationTrace.starts_supported_trace b nondup writable h isOffCurve isProgPda allowedSigners
  obtain ⟨final, lookup, owner, data, executable, retained, ledger⟩ :=
    GeneralVaultTrace.preserves_and_accounts trace created.lookup created.owner (by rw [created.length]; decide) positive
  have account : cN.acctOrEmpty (b.key ⟨0, by decide⟩) = final := by
    simp only [Chain.acctOrEmpty, lookup]
  rw [created.lamports] at ledger
  refine ⟨?_, by rw [account]; exact data, by rw [account]; exact retained, by rw [account]; exact ledger⟩
  refine ⟨by rw [account]; exact lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [account]; exact owner.trans created.owner
  · rw [account, data]; exact created.length
  · rw [account, data]; exact created.discriminator
  · rw [account, data]; exact created.keyA
  · rw [account, data]; exact created.keyB
  · rw [account, data]; exact created.keyC
  · rw [account, data]; exact created.recipient
  · rw [account]; exact executable.trans created.executable

/-- After any general trace from creation, arbitrary successful three-account
public calls targeting this Vault use an ORIGINAL creation key and pay the
ORIGINAL recipient. This includes writable authority metadata and derives
absence of aliases from the actual successful run. -/
theorem public_withdrawal_original_authority_and_recipient
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {cN : Chain} {spent credits : Nat}
    (trace : Trace program (b.key ⟨0, by decide⟩) isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) cN spent credits)
    {callMetas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds cN callMetas signers ix) (count : callMetas.length = 3)
    (target : (callMetas[1]?).map TxAccMeta.key = some (b.key ⟨0, by decide⟩))
    (run : entrypoint ACC_MEM_LO (serializeTx cN callMetas signers ix program) = .ok () post) :
    ∃ authority ∈ signers,
      (authority = b.key ⟨3, by decide⟩ ∨ authority = b.key ⟨4, by decide⟩ ∨ authority = b.key ⟨5, by decide⟩) ∧
      (callMetas[2]?).map TxAccMeta.key = some (b.key ⟨1, by decide⟩) := by
  have created := (preserves_fields_and_accounts b nondup writable h trace).1
  obtain creation | withdrawal := WithdrawalNormalization.public_success_shape bounds run
  · omega
  · obtain ⟨_, withdrawRun, _⟩ := withdrawal
    obtain ⟨slots, _, actual⟩ := ArbitraryWithdrawal.successful bounds withdrawRun
    have vaultKey : slots.key ⟨1, by decide⟩ = b.key ⟨0, by decide⟩ := by
      rw [List.getElem?_eq_getElem (by omega)] at target
      exact Option.some.inj target
    have recipientMeta : (callMetas[2]?).map TxAccMeta.key = some (slots.key ⟨2, by decide⟩) := by
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    have original := actual.original
    have destination := actual.destination
    rw [vaultKey] at original destination
    unfold WithdrawalAuthorization.OriginalKey at original
    rw [created.keyA, created.keyB, created.keyC] at original
    rw [created.recipient] at destination
    refine ⟨_, actual.signed, ?_, ?_⟩
    · rcases original with a | bb | cc
      · exact Or.inl a.symm
      · exact Or.inr (Or.inl bb.symm)
      · exact Or.inr (Or.inr cc.symm)
    · rw [recipientMeta, ← destination]

end Creation
end VaultV1.Proofs.GeneralCreationTrace
