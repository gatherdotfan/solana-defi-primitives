import VaultV1.Proofs.InboundCommit
import VaultV1.Proofs.InboundOtherData

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.InboundRecipientCommit

/-- Real syscall filtering preserves original recipient metadata and data.
The descriptor's info-length word comes from actual decoding. -/
theorem syscall_immutable {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (geometry : InboundOtherData.OwnGeometry recipient)
    (headerLength : memReadU64 caller.mem (recipient.lamportsPtr + 8) = recipient.dataLen)
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    memReadPubkey after.mem recipient.ownerPtr = memReadPubkey caller.mem recipient.ownerPtr ∧
      memReadU64 after.mem (recipient.lamportsPtr + 8) = recipient.dataLen ∧
      (∀ off : Nat, off < recipient.dataLen.toNat →
        after.mem (recipient.dataPtr + UInt64.ofNat off) = caller.mem (recipient.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundRuntime.syscall_success target length opcode run
  have member := resolveCpiInfos_mem_subset resolved recipient (by simp)
  have infoLength := InboundCommit.decoded_info_length caller.mem infos count.toNat recipient member
  obtain ⟨owner, _, header, data⟩ := InboundOtherData.recipient_immutable marshaled resolved unique geometry
    infoLength headerLength executed
  have same (a : Ptr)
      (unchanged : commitCpiCalleeWritable caller.mem
        (InboundRuntime.invocation caller ix infos count seeds groups) post a = caller.mem a) :
      after.mem a = caller.mem a := by
    rw [frame]
    split
    · exact unchanged
    · rfl
  exact ⟨InboundCommit.key_agree _ _ _ (fun off h => same _ (owner off h)),
    (InboundWriteback.word_agree _ _ _ (fun off h => same _ (header off h))).trans headerLength,
    fun off h => same _ (data off h)⟩

/-- Exact persistent recipient state and credit readback immediately after the
actual successful CPI. Caller continuation effects are not hidden in this lemma. -/
theorem recipient_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n) (ri : Fin n)
    {caller after : SvmState} {ix infos count seeds groups : UInt64}
    {authority vault recipient : CpiAccountInfo}
    (input : InboundCommit.SlotInput b ri caller recipient)
    (privileges : caller.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (geometry : InboundOtherData.OwnGeometry recipient)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    let next := commitTx c metas signers after
    let updated := next.acctOrEmpty (b.key ri)
    let amount := (caller.readU64 ((InboundRuntime.invocation caller ix infos count seeds groups).dataPtr + 1)).toNat
    next.accts (b.key ri) = some updated ∧ updated.owner = (b.acct ri).owner ∧
      updated.data = (b.acct ri).data ∧ updated.executable = (b.acct ri).executable ∧
      updated.lamports.toNat = (b.acct ri).lamports.toNat + amount ∧
      (b.acct ri).lamports.toNat ≤ updated.lamports.toNat := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundRuntime.syscall_success target length opcode run
  have writable := (InboundWriteback.withdrawal_writable marshaled resolved unique executed).2
  have actualWritable := InboundCommit.caller_writable b ri input.nondup
    (mem := caller.mem) (inv := InboundRuntime.invocation caller ix infos count seeds groups)
    (info := recipient) privileges input.lamports writable
  obtain ⟨owner, len, data⟩ := syscall_immutable target length opcode resolved unique geometry input.headerLength run
  have balance := InboundTransfer.syscall_transfer target length opcode resolved unique
    vaultBound geometry.lamportsBound separate run
  have ownerAfter : accOwner after (b.slotPtr ri.val) = (b.acct ri).owner := by
    change memReadPubkey after.mem (AccountView.ownerPtr (b.slotPtr ri.val)) = _
    rw [← input.ownerPtr]
    exact owner.trans input.owner
  have lenAfter : (after.readU64 (b.slotPtr ri.val + ABI.accDataLenOffset)).toNat = (b.acct ri).data.size := by
    have address : recipient.lamportsPtr + 8 = b.slotPtr ri.val + ABI.accDataLenOffset := by
      rw [input.lamports, UInt64.add_assoc]
      rfl
    rw [address] at len
    exact (congrArg UInt64.toNat len).trans input.length
  have readback := readback_of_fields (b := b) (i := ri) ⟨input.nondup, actualWritable⟩ ownerAfter lenAfter
  have dataSame : readByteArray after (b.dataPtr ri.val) (b.acct ri).data.size = (b.acct ri).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside, ← input.dataPtr,
      data off (by rwa [input.length])]
    exact input.data off inside
  have credit := balance.2.1
  rw [input.balance, input.lamports] at credit
  exact ⟨readback.lookup, readback.owner_eq, readback.data_eq.trans dataSame,
    readback.executable_eq, by rw [readback.lamports_eq_read]; exact credit,
    by rw [readback.lamports_eq_read]; omega⟩

end VaultV1.Proofs.InboundRecipientCommit
