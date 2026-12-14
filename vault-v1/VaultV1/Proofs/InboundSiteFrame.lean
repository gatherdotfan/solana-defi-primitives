import VaultV1.Proofs.InboundSite
import VaultV1.Proofs.InboundCommit
import VaultV1.Proofs.InboundNormalization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundSiteFrame

/-- Actual immutable writeback under one fixed installed handler. Header
coherence is an explicit caller-integration condition, not SDK admission. -/
theorem immutable {s t environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : InboundSite.Installed program environment fallback s)
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some [authority, vault, recipient])
    (geometry : InboundData.Geometry vault recipient)
    (headerLength : memReadU64 s.mem (vault.lamportsPtr + 8) = vault.dataLen)
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    memReadPubkey t.mem vault.ownerPtr = memReadPubkey s.mem vault.ownerPtr ∧
      memReadU64 t.mem (vault.lamportsPtr + 8) = vault.dataLen ∧
      (∀ off : Nat, off < vault.dataLen.toNat →
        t.mem (vault.dataPtr + UInt64.ofNat off) = s.mem (vault.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundSite.success installed target length opcode run
  have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
  have member := resolveCpiInfos_mem_subset resolved vault (by simp)
  have infoLength := InboundCommit.decoded_info_length s.mem infos count.toNat vault member
  obtain ⟨owner, _, header, data⟩ := InboundData.immutable marshaled resolved unique geometry
    infoLength headerLength executed
  have same (a : Ptr)
      (unchanged : commitCpiCalleeWritable s.mem
        (InboundRuntime.invocation s ix infos count seeds groups) post a = s.mem a) :
      t.mem a = s.mem a := by
    rw [frame]
    split
    · exact unchanged
    · rfl
  exact ⟨InboundCommit.key_agree _ _ _ (fun off h => same _ (owner off h)),
    (InboundWriteback.word_agree _ _ _ (fun off h => same _ (header off h))).trans headerLength,
    fun off h => same _ (data off h)⟩

end VaultV1.Proofs.InboundSiteFrame
