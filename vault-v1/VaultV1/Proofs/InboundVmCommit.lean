import VaultV1.Proofs.InboundVmTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.InboundVmCommit

/-- One persistent commit after a whole actual same-VM CPI trace. The original
serialized caller slot is used throughout; it is never reconstructed between
calls. Writability and canonical input fields concern the original caller only. -/
theorem vault_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n) (vi : Fin n)
    {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {vault recipient : CpiAccountInfo} {amount : Nat}
    (input : InboundCommit.SlotInput b vi s vault)
    (writable : metaIsWritable metas (b.key vi) = true)
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (trace : InboundVmTrace.Trace program vault recipient s t amount) :
    let next := commitTx c metas signers t
    let updated := next.acctOrEmpty (b.key vi)
    next.accts (b.key vi) = some updated ∧ updated.owner = (b.acct vi).owner ∧
      updated.data = (b.acct vi).data ∧ updated.executable = (b.acct vi).executable ∧
      updated.lamports.toNat + amount = (b.acct vi).lamports.toNat := by
  have effect := (InboundVmTrace.effects geometry installed input.headerLength trace).2
  have ownerAfter : accOwner t (b.slotPtr vi.val) = (b.acct vi).owner := by
    change memReadPubkey t.mem (AccountView.ownerPtr (b.slotPtr vi.val)) = _
    rw [← input.ownerPtr]
    exact effect.owner.trans input.owner
  have lenAfter : (t.readU64 (b.slotPtr vi.val + ABI.accDataLenOffset)).toNat = (b.acct vi).data.size := by
    have address : vault.lamportsPtr + 8 = b.slotPtr vi.val + ABI.accDataLenOffset := by
      rw [input.lamports, UInt64.add_assoc]
      rfl
    have len := effect.header.trans input.headerLength
    rw [address] at len
    exact (congrArg UInt64.toNat len).trans input.length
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

end VaultV1.Proofs.InboundVmCommit
