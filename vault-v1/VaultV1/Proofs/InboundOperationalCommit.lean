import VaultV1.Proofs.InboundAgaveCommit
import VaultV1.Proofs.InboundTraceAuthorization
import VaultV1.Proofs.WithdrawalAuthorization

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.InboundOperationalCommit
open AgaveAccountAdapter

/-- Actual repeated same-VM calls preserve any initial lower bound no greater
than the installed environment's reserve. Rejected calls retain their input. -/
theorem lower_bound {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount minimum : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (trace : InboundVmTrace.Trace program vault recipient s t amount)
    (initial : minimum ≤ (s.readU64 vault.lamportsPtr).toNat)
    (reserve : minimum ≤ effectiveReserve environment.rent.lamportsPerByteYear
      environment.rent.exemptionThresholdBits) :
    minimum ≤ (t.readU64 vault.lamportsPtr).toNat := by
  induction trace with
  | nil => exact initial
  | cons step tail ih =>
    cases step with
    | withdrawal target length opcode resolved run =>
      obtain ⟨cs,post,marshaled,executed,_⟩ := InboundSite.success installed target length opcode run
      have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
      have transfer := InboundSite.transfer installed target length opcode resolved unique
        geometry.immutable.lamportsBound geometry.recipientBound geometry.separate run
      have retained := transfer.2.2.1
      rw [installed.rent] at retained
      exact ih (InboundSite.preserved installed run) (Nat.le_trans reserve retained)
    | rejected run =>
      have same := InboundRollback.syscall_error_state _ _ _ _ _ _ _ _ run
      subst_vars
      exact ih installed initial

/-- A runtime-backed committed edge. Its fields describe actual input binding,
VM execution and final deserialization; no Vault postcondition is a field.
Arbitrary caller instructions and runtime binary refinement remain external. -/
inductive Execution (program key : Pubkey) (signers : List Pubkey) : Chain → Chain → Nat → Prop where
  | calls {c : Chain} {metas : List TxAccMeta}
      {outerIx : ByteArray} {caller : Pubkey} {n : Nat}
      (b : TxSlotBundle c metas signers outerIx caller n) (vi : Fin n)
      {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
      {vault recipient : CpiAccountInfo} {amount : Nat}
      {budget : Nat → Nat → Bool} {directMapping : Bool} {originalLength maxLength : Nat}
      {acceptedAccount : ChainAcct}
      (identity : b.key vi = key)
      (input : InboundAgaveCommit.Input b vi s vault)
      (writable : metaIsWritable metas (b.key vi) = true)
      (foreign : (b.acct vi).owner ≠ caller)
      (geometry : InboundVmTrace.Geometry vault recipient)
      (installed : InboundSite.Installed program environment fallback s)
      (trace : InboundVmTrace.Trace program vault recipient s t amount)
      (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
      (binding : InboundTraceAuthorization.Bound b trace)
      (accepted : deserialize budget caller true directMapping originalLength maxLength
        { b.acct vi with lamports := t.readU64 vault.lamportsPtr }
        (headerObservation t (b.slotPtr vi.val)) = some acceptedAccount) :
      Execution program key signers c (commitTx c metas signers t) amount

/-- The runtime commit edge supplies the invariant needed by the lifetime
induction directly from execution and readback, including positive retention. -/
theorem effect {program key : Pubkey} {signers : List Pubkey} {c next : Chain} {amount : Nat} {old : ChainAcct}
    (execution : Execution program key signers c next amount)
    (present : c.accts key = some old) (positive : 0 < old.lamports.toNat) :
    ∃ updated, next.accts key = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧ updated.lamports.toNat + amount = old.lamports.toNat := by
  cases execution with
  | @calls metas outerIx caller n b vi s t environment fallback vault recipient amount
      budget directMapping originalLength maxLength acceptedAccount identity input writable foreign
      geometry installed trace _privileges _binding accepted =>
    have oldEq : b.acct vi = old := by
      simp only [TxSlotBundle.acct, identity, Chain.acctOrEmpty, present]
    have committed := InboundAgaveCommit.vault_commit b vi input writable foreign geometry installed trace accepted
    have retained : 1 ≤ (t.readU64 vault.lamportsPtr).toNat :=
      lower_bound geometry installed trace (by rw [input.balance, oldEq]; omega)
        (by have := effectiveReserve_positive environment.rent.lamportsPerByteYear
              environment.rent.exemptionThresholdBits; omega)
    have ownerAfter : accOwner t (b.slotPtr vi.val) = (b.acct vi).owner := by
      change memReadPubkey t.mem (AccountView.ownerPtr (b.slotPtr vi.val)) = _
      rw [← input.ownerPtr]
      exact (InboundContentTrace.effects geometry installed trace).2.owner.trans input.owner
    have lenAfter := AgaveForeignAccount.final_header_length
      (a := { b.acct vi with lamports := t.readU64 vault.lamportsPtr }) foreign accepted
    have readback := readback_of_fields (b := b) (i := vi) ⟨input.nondup,writable⟩ ownerAfter lenAfter
    have balance := readback.lamports_eq_read
    rw [← input.lamports] at balance
    rw [identity, oldEq] at committed
    rw [identity] at balance
    refine ⟨(commitTx c metas signers t).acctOrEmpty key,committed.1,committed.2.1,committed.2.2.1,
      committed.2.2.2.1,?_,committed.2.2.2.2⟩
    rw [balance]
    omega

/-- Protected input data identifies stored keys with the original authoritative
account, using the original serializer only as a byte correspondence witness. -/
theorem input_key {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {caller : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix caller n) (vi : Fin n)
    {s : SvmState} {vault : CpiAccountInfo}
    (input : InboundAgaveCommit.Input b vi s vault) (off : UInt64)
    (fits : off.toNat + 32 ≤ (b.acct vi).data.size) :
    memReadPubkey s.mem (vault.dataPtr + off) = byteArrayReadPubkey (b.acct vi).data off.toNat := by
  have original := (b.slot_info input.nondup).2.2.2.2.2.2.2.2.2
  have fields : memReadPubkey s.mem (vault.dataPtr + off) =
      memReadPubkey b.sPre.mem (vault.dataPtr + off) := by
    apply InboundCommit.key_agree
    intro k hk
    have address : vault.dataPtr + off + UInt64.ofNat k =
        vault.dataPtr + UInt64.ofNat (off.toNat + k) := by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rw [address, input.data (off.toNat + k) (by omega), input.dataPtr]
    exact (original (off.toNat + k) (by omega)).symm
  rw [fields, input.dataPtr]
  exact (pre_pubkey_eq b input.nondup fits).symm

/-- The actual committed VM edge cannot debit an initialized Vault without an
original stored transaction signer. Pointer identity and the external signature
verifier remain explicit boundaries; mutable signer flags are never premises. -/
theorem authorized {program key : Pubkey} {signers : List Pubkey}
    {c next : Chain} {amount : Nat} {old : ChainAcct}
    (execution : Execution program key signers c next amount)
    (present : c.accts key = some old) (size : old.data.size = 144)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey old.data key → ¬ ConcreteIsOffCurvePda key) :
    0 < amount → ∃ signer ∈ signers, WithdrawalAuthorization.OriginalKey old.data signer := by
  cases execution with
  | @calls metas outerIx caller n b vi s t environment fallback vault recipient amount
      budget directMapping originalLength maxLength acceptedAccount identity input writable foreign
      geometry installed trace privileges binding accepted =>
    have oldEq : b.acct vi = old := by
      simp only [TxSlotBundle.acct, identity, Chain.acctOrEmpty, present]
    have length : vault.dataLen = 144 := by
      apply UInt64.toNat_inj.mp
      change vault.dataLen.toNat = 144
      simpa only [oldEq, size] using input.length
    have field (off : UInt64) (fits : off.toNat + 32 ≤ 144) :
        memReadPubkey s.mem (vault.dataPtr + off) = byteArrayReadPubkey old.data off.toNat := by
      have read := input_key b vi input off (by rw [oldEq,size]; exact fits)
      simpa only [oldEq] using read
    have ordinaryMemory : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
        ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem (vault.dataPtr + off)) := by
      intro off selected
      rcases selected with rfl | rfl | rfl
      · rw [field keyAOff (by decide)]
        exact ordinary _ (Or.inl rfl)
      · rw [field keyBOff (by decide)]
        exact ordinary _ (Or.inr (Or.inl rfl))
      · rw [field keyCOff (by decide)]
        exact ordinary _ (Or.inr (Or.inr rfl))
    intro positive
    obtain ⟨signer,signed,member⟩ := InboundTraceAuthorization.authorized b geometry installed
      length privileges ordinaryMemory trace binding positive
    refine ⟨signer,signed,?_⟩
    rw [field keyAOff (by decide), field keyBOff (by decide), field keyCOff (by decide)] at member
    exact member

end VaultV1.Proofs.InboundOperationalCommit
