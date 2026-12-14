import VaultV1.Proofs.InboundContentTrace
import VaultV1.Proofs.AgaveForeignAccount

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundAuthoritative

/-- Original caller content corresponds to authoritative account state. The
mutable raw header is deliberately not included. Pointer identity and memory
protection establishing these input facts are runtime integration boundaries. -/
structure Input (a : ChainAcct) (s : SvmState) (info : CpiAccountInfo) : Prop where
  owner : memReadPubkey s.mem info.ownerPtr = a.owner
  length : info.dataLen.toNat = a.data.size
  data : ∀ off : Nat, off < a.data.size →
    s.mem (info.dataPtr + UInt64.ofNat off) = byteArrayRead a.data off

/-- The actual callee account record preserves authoritative owner/data. Its
length is obtained from actual callee serialization and withdrawal, never from
the caller's mutable header. -/
theorem callee_record {program : Pubkey} {s environment cs post : SvmState}
    {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo} {a : ChainAcct}
    (input : Input a s vault)
    (marshaled : marshalCpiCalleeState program s.mem inv = some cs)
    (resolved : resolveCpiInfos s.mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey s.mem)).Nodup)
    (run : withdraw ACC_MEM_LO (mkCalleeState environment cs) = .ok () post) :
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 1
    readChainAcctFromSlot post a.key slot a.executable =
      { a with lamports := post.readU64 (slot + ABI.accLamportsOffset) } := by
  obtain ⟨ownerBytes, lengthBytes, data⟩ := InboundDataFrame.callee_fields marshaled resolved unique run
  let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 1
  have owner : readPubkey post (AccountView.ownerPtr slot) = a.owner := by
    have read : memReadPubkey post.mem (AccountView.ownerPtr slot) = memReadPubkey s.mem vault.ownerPtr := by
      apply pubkeyToBytes_injective
      simpa only [memReadBytes_32_eq_pubkeyToBytes_mem] using ownerBytes
    exact read.trans input.owner
  have length : post.readU64 (slot + ABI.accDataLenOffset) = vault.dataLen := by
    apply u64ToLeBytes_injective
    simpa only [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64] using lengthBytes
  have bytes : readByteArray post (AccountView.dataPtr slot) a.data.size = a.data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside]
    exact (data off (by rwa [input.length])).trans (input.data off inside)
  dsimp only
  unfold readChainAcctFromSlot
  change ChainAcct.mk a.key (readPubkey post (AccountView.ownerPtr slot))
    (post.readU64 (slot + ABI.accLamportsOffset))
    (readByteArray post (AccountView.dataPtr slot)
      (post.readU64 (slot + ABI.accDataLenOffset)).toNat) a.executable = _
  rw [owner, length, input.length, bytes]

/-- The real runtime call yields an actual callee record whose balance agrees
with caller writeback. All immutable authoritative fields are derived. -/
theorem syscall_record {program : Pubkey} {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo} {a : ChainAcct}
    (input : Input a s vault)
    (installed : InboundSite.Installed program environment fallback s)
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some [authority, vault, recipient])
    (geometry : InboundVmTrace.Geometry vault recipient)
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    let inv := InboundRuntime.invocation s ix infos count seeds groups
    ∃ cs post, marshalCpiCalleeState program s.mem inv = some cs ∧
      withdraw ACC_MEM_LO (mkCalleeState environment cs) = .ok () post ∧
      readChainAcctFromSlot post a.key (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 1) a.executable =
        { a with lamports := t.readU64 vault.lamportsPtr } := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundSite.success installed target length opcode run
  have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
  have fields := callee_record input marshaled resolved unique executed
  have writable := (InboundWriteback.withdrawal_writable marshaled resolved unique executed).1
  have member := resolveCpiInfos_mem_subset resolved vault (by simp)
  have word := InboundWriteback.word_agree t.mem
    (commitCpiCalleeWritable s.mem (InboundRuntime.invocation s ix infos count seeds groups) post)
    vault.lamportsPtr (fun k hk => by
      rw [frame, InboundRuntime.committed_lamport_writable member writable k hk]; rfl)
  have proposal := InboundWriteback.vault_lamports (post := post) resolved unique writable
    geometry.immutable.lamportsBound geometry.separate
  have balance := word.trans proposal
  rw [memReadU64_eq_readU64] at balance
  refine ⟨cs, post, marshaled, executed, ?_⟩
  rw [fields]
  change { a with lamports := post.readU64 _ } = { a with lamports := t.readU64 vault.lamportsPtr }
  rw [balance]

end VaultV1.Proofs.InboundAuthoritative
