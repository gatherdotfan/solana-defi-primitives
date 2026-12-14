import VaultV1.Proofs.InboundData
import VaultV1.Proofs.InboundTransfer
import VaultV1.Proofs.InboundAuthentication
import LeanSVM.Verify.TxCommitFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.InboundCommit

/-! Persistent readback at an actual inbound syscall boundary. Original caller
slot provenance is explicit. The commit is real `commitTx`; no resulting Vault
invariant is a premise. An enclosing caller's later code needs its own frame. -/

theorem decoded_info_length (mem : Ptr → UInt8) (base : Ptr) (n : Nat)
    (info : CpiAccountInfo) (member : info ∈ decodeCpiInfos mem base n) :
    memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing base with
  | zero => simp [decodeCpiInfos] at member
  | succ n ih =>
    simp only [decodeCpiInfos, List.mem_cons] at member
    rcases member with head | tail
    · subst info; rfl
    · exact ih (base + 56) tail

/-- Caller writability is recovered from the pinned serialized table. -/
theorem caller_writable
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {callerProgram : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix callerProgram n) (i : Fin n)
    (nondup : b.nonDup i = true) {mem : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    (privileges : inv.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : info.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (writable : cpiMetaAllowsWrite mem inv info = true) :
    metaIsWritable metas (b.key i) = true := by
  have mapping := b.bundle_callerSlotPrivileges_at nondup
  unfold cpiMetaAllowsWrite cpiCallerPrivileges at writable
  rw [privileges, pointer, mapping] at writable
  cases flag : metaIsWritable metas (b.key i)
  · simp [flag] at writable
  · rfl

/-- Canonical caller fields before a CPI; all clauses concern the input. -/
structure SlotInput {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {callerProgram : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix callerProgram n) (i : Fin n)
    (caller : SvmState) (info : CpiAccountInfo) : Prop where
  nondup : b.nonDup i = true
  lamports : info.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset
  ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr i.val)
  dataPtr : info.dataPtr = b.dataPtr i.val
  length : info.dataLen.toNat = (b.acct i).data.size
  headerLength : memReadU64 caller.mem (info.lamportsPtr + 8) = info.dataLen
  owner : memReadPubkey caller.mem info.ownerPtr = (b.acct i).owner
  balance : caller.readU64 info.lamportsPtr = (b.acct i).lamports
  data : ∀ off : Nat, off < (b.acct i).data.size →
    caller.mem (info.dataPtr + UInt64.ofNat off) = byteArrayRead (b.acct i).data off

theorem key_agree (m n : Ptr → UInt8) (p : Ptr)
    (bytes : ∀ off : Nat, off < 32 → m (p + UInt64.ofNat off) = n (p + UInt64.ofNat off)) :
    memReadPubkey m p = memReadPubkey n p := by
  have word (off : Nat) (bound : off + 8 ≤ 32) :
      memReadU64 m (p + UInt64.ofNat off) = memReadU64 n (p + UInt64.ofNat off) := by
    apply InboundWriteback.word_agree
    intro k hk
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact bytes (off + k) (by omega)
  have w0 := word 0 (by decide)
  have w8 := word 8 (by decide)
  have w16 := word 16 (by decide)
  have w24 := word 24 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at w0 w8 w16 w24
  unfold memReadPubkey
  rw [w0, w8, w16, w24]

/-- Real syscall filtering preserves original Vault metadata and data.
The descriptor's info-length word comes from actual decoding. -/
theorem syscall_immutable {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (geometry : InboundData.Geometry vault recipient)
    (headerLength : memReadU64 caller.mem (vault.lamportsPtr + 8) = vault.dataLen)
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    memReadPubkey after.mem vault.ownerPtr = memReadPubkey caller.mem vault.ownerPtr ∧
      memReadU64 after.mem (vault.lamportsPtr + 8) = vault.dataLen ∧
      (∀ off : Nat, off < vault.dataLen.toNat →
        after.mem (vault.dataPtr + UInt64.ofNat off) = caller.mem (vault.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundRuntime.syscall_success target length opcode run
  have member := resolveCpiInfos_mem_subset resolved vault (by simp)
  have infoLength := decoded_info_length caller.mem infos count.toNat vault member
  obtain ⟨owner, _, header, data⟩ := InboundData.immutable marshaled resolved unique geometry
    infoLength headerLength executed
  have same (a : Ptr)
      (unchanged : commitCpiCalleeWritable caller.mem
        (InboundRuntime.invocation caller ix infos count seeds groups) post a = caller.mem a) :
      after.mem a = caller.mem a := by
    rw [frame]
    split
    · exact unchanged
    · rfl
  exact ⟨key_agree _ _ _ (fun off h => same _ (owner off h)),
    (InboundWriteback.word_agree _ _ _ (fun off h => same _ (header off h))).trans headerLength,
    fun off h => same _ (data off h)⟩

/-- Exact persistent immutable Vault and balance readback immediately after the
actual successful CPI. Caller continuation effects are not hidden in this lemma. -/
theorem vault_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n) (vi : Fin n)
    {caller after : SvmState} {ix infos count seeds groups : UInt64}
    {authority vault recipient : CpiAccountInfo}
    (input : SlotInput b vi caller vault)
    (privileges : caller.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (geometry : InboundData.Geometry vault recipient)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    let next := commitTx c metas signers after
    let updated := next.acctOrEmpty (b.key vi)
    let amount := (caller.readU64 ((InboundRuntime.invocation caller ix infos count seeds groups).dataPtr + 1)).toNat
    next.accts (b.key vi) = some updated ∧ updated.owner = (b.acct vi).owner ∧
      updated.data = (b.acct vi).data ∧ updated.executable = (b.acct vi).executable ∧
      updated.lamports.toNat + amount = (b.acct vi).lamports.toNat ∧
      0 < updated.lamports.toNat := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundRuntime.syscall_success target length opcode run
  have writable := (InboundWriteback.withdrawal_writable marshaled resolved unique executed).1
  have actualWritable := caller_writable b vi input.nondup
    (mem := caller.mem) (inv := InboundRuntime.invocation caller ix infos count seeds groups)
    (info := vault) privileges input.lamports writable
  obtain ⟨owner, len, data⟩ := syscall_immutable target length opcode resolved unique geometry input.headerLength run
  have balance := InboundTransfer.syscall_transfer target length opcode resolved unique
    geometry.lamportsBound recipientBound separate run
  have ownerAfter : accOwner after (b.slotPtr vi.val) = (b.acct vi).owner := by
    change memReadPubkey after.mem (AccountView.ownerPtr (b.slotPtr vi.val)) = _
    rw [← input.ownerPtr]
    exact owner.trans input.owner
  have lenAfter : (after.readU64 (b.slotPtr vi.val + ABI.accDataLenOffset)).toNat = (b.acct vi).data.size := by
    have address : vault.lamportsPtr + 8 = b.slotPtr vi.val + ABI.accDataLenOffset := by
      rw [input.lamports, UInt64.add_assoc]
      rfl
    rw [address] at len
    exact (congrArg UInt64.toNat len).trans input.length
  have readback := readback_of_fields (b := b) (i := vi) ⟨input.nondup, actualWritable⟩ ownerAfter lenAfter
  have dataSame : readByteArray after (b.dataPtr vi.val) (b.acct vi).data.size = (b.acct vi).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside, ← input.dataPtr,
      data off (by rwa [input.length])]
    exact input.data off inside
  have debit := balance.1
  rw [input.balance] at debit
  have positive := balance.2.2.2
  rw [input.lamports] at debit positive
  exact ⟨readback.lookup, readback.owner_eq, readback.data_eq.trans dataSame,
    readback.executable_eq, by rw [readback.lamports_eq_read]; exact debit,
    by rw [readback.lamports_eq_read]; exact positive⟩

end VaultV1.Proofs.InboundCommit
