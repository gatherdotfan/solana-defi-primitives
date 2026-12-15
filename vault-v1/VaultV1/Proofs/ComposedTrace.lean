import VaultV1.Proofs.AgaveCreationTrace
import VaultV1.Proofs.GeneralCreationTrace
import VaultV1.Proofs.InboundOperationalCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.ComposedTrace

/-! Composition of the existing top-level and authoritative nested-runtime
models and committed actual same-VM withdrawal traces. Each nested model
transaction has its own authenticated signer set. The operational branch uses
actual syscall execution, final deserialization and commitTx readback. Arbitrary
Agave bytecode and arbitrary caller continuation coverage remain separate
obligations; authenticated slot/key identity is explicit in the operational branch. -/

inductive Trace (program vault : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) : Chain → Chain → Nat → Nat → Prop where
  | top {c t : Chain} {spent credits : Nat}
      (run : GeneralVaultTrace.Trace program vault isOffCurve isProgPda allowedSigners c t spent credits) :
      Trace program vault isOffCurve isProgPda allowedSigners c t spent credits
  | nested {c t : Chain} {spent credits : Nat} (signers : List Pubkey)
      (run : AgaveNestedTrace.Trace program vault signers c t spent credits) :
      Trace program vault isOffCurve isProgPda allowedSigners c t spent credits
  | vm {c t : Chain} {spent : Nat} (signers : List Pubkey)
      (run : InboundOperationalCommit.Execution program vault signers c t spent) :
      Trace program vault isOffCurve isProgPda allowedSigners c t spent 0
  | sequence {c m t : Chain} {spent₁ credits₁ spent₂ credits₂ : Nat}
      (first : Trace program vault isOffCurve isProgPda allowedSigners c m spent₁ credits₁)
      (next : Trace program vault isOffCurve isProgPda allowedSigners m t spent₂ credits₂) :
      Trace program vault isOffCurve isProgPda allowedSigners c t (spent₁ + spent₂) (credits₁ + credits₂)
  | abort {c tentative : Chain} {spent credits : Nat}
      (discarded : Trace program vault isOffCurve isProgPda allowedSigners c tentative spent credits) :
      Trace program vault isOffCurve isProgPda allowedSigners c c 0 0

/-- Complete immutable data and exact accounting survive arbitrary finite
interleavings, changing transaction signer sets, and enclosing rollback. -/
theorem preserves
    {program vault : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c t : Chain} {spent credits : Nat}
    {old : ChainAcct}
    (trace : Trace program vault isOffCurve isProgPda allowedSigners c t spent credits)
    (present : c.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey old.data key → ¬ ConcreteIsOffCurvePda key) :
    ∃ updated, t.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      updated.lamports.toNat + spent = old.lamports.toNat + credits := by
  induction trace generalizing old with
  | top run => exact GeneralVaultTrace.preserves_and_accounts run present owner nonempty positive
  | nested signers run =>
    obtain ⟨updated, lookup, ownerSame, data, executable, retained, ledger, _⟩ :=
      AgaveNestedTrace.preserves run present owner nonempty positive ordinary
    exact ⟨updated, lookup, ownerSame, data, executable, retained, ledger⟩
  | vm signers run =>
    obtain ⟨updated,lookup,ownerSame,data,executable,retained,ledger⟩ :=
      InboundOperationalCommit.effect run present positive
    exact ⟨updated,lookup,ownerSame,data,executable,retained,by simpa using ledger⟩
  | sequence first next ih₁ ih₂ =>
    obtain ⟨middle, lookup₁, owner₁, data₁, exec₁, positive₁, ledger₁⟩ :=
      ih₁ present owner nonempty positive ordinary
    have ordinaryMiddle : ∀ key, WithdrawalAuthorization.OriginalKey middle.data key →
        ¬ ConcreteIsOffCurvePda key := by simpa only [data₁] using ordinary
    obtain ⟨updated, lookup₂, owner₂, data₂, exec₂, positive₂, ledger₂⟩ :=
      ih₂ lookup₁ (owner₁.trans owner) (by rwa [data₁]) positive₁ ordinaryMiddle
    exact ⟨updated, lookup₂, owner₂.trans owner₁, data₂.trans data₁, exec₂.trans exec₁,
      positive₂, by omega⟩
  | abort => exact ⟨old, present, rfl, rfl, rfl, positive, by omega⟩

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

/-- The initial invariant is derived from actual public creation, not assumed.
Runtime signature verification supplies only the ordinary-key property. -/
theorem after_creation
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {final : Chain} {spent credits : Nat}
    (trace : Trace program (b.key ⟨0, by decide⟩) isOffCurve isProgPda allowedSigners
      (executeChainTxn c program entrypoint metas creationSigners instruction) final spent credits) :
    Create.CreatedVault final program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports (b.acct ⟨0, by decide⟩).executable ∧
    (final.acctOrEmpty (b.key ⟨0, by decide⟩)).data =
      ((executeChainTxn c program entrypoint metas creationSigners instruction).acctOrEmpty
        (b.key ⟨0, by decide⟩)).data ∧
    0 < (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat ∧
    (final.acctOrEmpty (b.key ⟨0, by decide⟩)).lamports.toNat + spent =
      (b.acct ⟨0, by decide⟩).lamports.toNat + credits := by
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
  obtain ⟨updated, lookup, owner, data, executable, positive, ledger⟩ :=
    preserves trace created.lookup created.owner (by rw [created.length]; decide) initialPositive ordinary
  have account : final.acctOrEmpty (b.key ⟨0, by decide⟩) = updated := by simp only [Chain.acctOrEmpty, lookup]
  rw [created.lamports] at ledger
  refine ⟨?_, by rw [account]; exact data, by rwa [account], by rwa [account]⟩
  refine ⟨by rw [account]; exact lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [account]; exact owner.trans created.owner
  · rw [account, data]; exact created.length
  · rw [account, data]; exact created.discriminator
  · rw [account, data]; exact created.keyA
  · rw [account, data]; exact created.keyB
  · rw [account, data]; exact created.keyC
  · rw [account, data]; exact created.recipient
  · rw [account]; exact executable.trans created.executable

end Creation
end VaultV1.Proofs.ComposedTrace
