import VaultV1.Proofs.InboundContentTrace
import VaultV1.Proofs.AgaveForeignAccount

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.InboundAgaveCommit
open AgaveAccountAdapter

/-! Compose the actual same-VM CPI trace with the reviewed authoritative-account
final-deserialization adapter. Its acceptance supplies FINAL raw-header length;
no raw-header equality is required before or between calls. This still does not
model arbitrary caller continuation instructions or prove the Agave binary. -/

/-- Original serialized input facts, with the unsupported header-coherence
premise deliberately removed. -/
structure Input {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {callerProgram : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix callerProgram n) (i : Fin n)
    (s : SvmState) (info : CpiAccountInfo) : Prop where
  nondup : b.nonDup i = true
  lamports : info.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset
  ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr i.val)
  dataPtr : info.dataPtr = b.dataPtr i.val
  length : info.dataLen.toNat = (b.acct i).data.size
  owner : memReadPubkey s.mem info.ownerPtr = (b.acct i).owner
  balance : s.readU64 info.lamportsPtr = (b.acct i).lamports
  data : ∀ off : Nat, off < (b.acct i).data.size →
    s.mem (info.dataPtr + UInt64.ofNat off) = byteArrayRead (b.acct i).data off

/-- The modeled final runtime check derives the header length needed by real
commitTx. The authoritative post-CPI balance is the actual traced balance;
callee record correspondence is separately proved by InboundAuthoritative. -/
theorem vault_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n) (vi : Fin n)
    {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {vault recipient : CpiAccountInfo} {amount : Nat}
    {budget : Nat → Nat → Bool} {directMapping : Bool} {originalLength maxLength : Nat}
    {acceptedAccount : ChainAcct}
    (input : Input b vi s vault)
    (writable : metaIsWritable metas (b.key vi) = true)
    (foreign : (b.acct vi).owner ≠ callerProgram)
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (trace : InboundVmTrace.Trace program vault recipient s t amount)
    (accepted : deserialize budget callerProgram true directMapping originalLength maxLength
      { b.acct vi with lamports := t.readU64 vault.lamportsPtr }
      (headerObservation t (b.slotPtr vi.val)) = some acceptedAccount) :
    let next := commitTx c metas signers t
    let updated := next.acctOrEmpty (b.key vi)
    next.accts (b.key vi) = some updated ∧ updated.owner = (b.acct vi).owner ∧
      updated.data = (b.acct vi).data ∧ updated.executable = (b.acct vi).executable ∧
      updated.lamports.toNat + amount = (b.acct vi).lamports.toNat := by
  have effect := (InboundContentTrace.effects geometry installed trace).2
  have ownerAfter : accOwner t (b.slotPtr vi.val) = (b.acct vi).owner := by
    change memReadPubkey t.mem (AccountView.ownerPtr (b.slotPtr vi.val)) = _
    rw [← input.ownerPtr]
    exact effect.owner.trans input.owner
  have lenAfter : (t.readU64 (b.slotPtr vi.val + ABI.accDataLenOffset)).toNat = (b.acct vi).data.size :=
    AgaveForeignAccount.final_header_length
      (a := { b.acct vi with lamports := t.readU64 vault.lamportsPtr }) foreign accepted
  have readback := readback_of_fields (b := b) (i := vi) ⟨input.nondup, writable⟩ ownerAfter lenAfter
  have dataSame : readByteArray t (b.dataPtr vi.val) (b.acct vi).data.size = (b.acct vi).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside, ← input.dataPtr,
      effect.data off (by rwa [input.length])]
    exact input.data off inside
  have debit := effect.debit
  rw [input.balance, input.lamports] at debit
  exact ⟨readback.lookup, readback.owner_eq, readback.data_eq.trans dataSame,
    readback.executable_eq, by rw [readback.lamports_eq_read]; exact debit⟩

end VaultV1.Proofs.InboundAgaveCommit
