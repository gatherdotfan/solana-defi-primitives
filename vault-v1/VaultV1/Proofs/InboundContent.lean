import VaultV1.Proofs.InboundSiteFrame
open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.InboundWriteback VaultV1.Proofs.InboundData
namespace VaultV1.Proofs.InboundContent

/-! Owner/data preservation from actual writeback, independent of raw caller
header coherence. Length fields are intentionally not claimed unchanged. -/

private theorem one_outside (mem current : Ptr → UInt8) (inv : CpiInvocation)
    (post : SvmState) (slot : Ptr) (info : CpiAccountInfo) (x : Ptr)
    (outside : OutsideAccountWrites info x) :
    commitOneCpiAccount mem inv post slot info current x = current x := by
  unfold commitOneCpiAccount
  cases writable : cpiMetaAllowsWrite mem inv info
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · next noWrap =>
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true noWrap) outside.2.2.2.2,
        memPatchRange_outside _ _ _ _ _ _ outside.2.2.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.2.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.1]
    · rw [memPatchRange_outside _ _ _ _ _ _ outside.2.2.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.2.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.2.1,
        memPatchRange_outside _ _ _ _ _ _ outside.1]

private theorem byte_inside (p : Ptr) (len off : Nat)
    (bound : p.toNat + len ≤ 2 ^ 64) (inside : off < len) :
    inSpanNat p len (p + UInt64.ofNat off) := by
  unfold inSpanNat
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

private theorem actual_byte {mem : Ptr → UInt8} {inv : CpiInvocation} {post : SvmState}
    {authority vault recipient : CpiAccountInfo}
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (x : Ptr) (outside : OutsideAccountWrites recipient x)
    (target : ∀ current : Ptr → UInt8,
      commitOneCpiAccount mem inv post
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) vault current x = mem x) :
    commitCpiCalleeWritable mem inv post x = mem x := by
  have specs := specs_three resolved unique
  unfold commitCpiCalleeWritable
  rw [resolved]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique]
  rw [specs] at target
  simp only [List.map_cons, List.map_nil, commitCpiCalleeWritableGo, cpiCalleeAccSpec,
    Bool.false_eq_true, ite_false]
  rw [one_outside _ _ _ _ _ _ _ outside]
  exact target _

/-- Actual callee writeback preserves content even if the caller's raw
serialized header disagrees with its admitted AccountInfo descriptor. -/
theorem proposal {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (geometry : Geometry vault recipient)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    (∀ off : Nat, off < 32 → next (vault.ownerPtr + UInt64.ofNat off) =
      mem (vault.ownerPtr + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < vault.dataLen.toNat → next (vault.dataPtr + UInt64.ofNat off) =
      mem (vault.dataPtr + UInt64.ofNat off)) := by
  have writable := (withdrawal_writable marshaled resolved unique run).1
  obtain ⟨owner, _, data⟩ := InboundDataFrame.callee_fields marshaled resolved unique run
  refine ⟨?_, ?_⟩
  · intro off inside
    have within := byte_inside vault.ownerPtr 32 off geometry.ownerBound inside
    have tracked : ImmutableByte vault (vault.ownerPtr + UInt64.ofNat off) := Or.inl within
    apply actual_byte resolved unique _ (geometry.recipientOutside _ tracked)
    intro current
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_outside _ _ _ _ _ _ (geometry.ownerAfter _ within).2.2,
      memPatchRange_outside _ _ _ _ _ _ (geometry.ownerAfter _ within).2.1,
      memPatchRange_outside _ _ _ _ _ _ (geometry.ownerAfter _ within).1,
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.ownerBound inside]
    exact InboundDataFrame.bytes_equal _ _ _ _ _ owner off inside
  · intro off inside
    have within := byte_inside vault.dataPtr vault.dataLen.toNat off geometry.dataBound inside
    have tracked : ImmutableByte vault (vault.dataPtr + UInt64.ofNat off) := Or.inr (Or.inr (Or.inr within))
    apply actual_byte resolved unique _ (geometry.recipientOutside _ tracked)
    intro current
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.dataBound inside]
    exact data off inside

/-- Actual syscall filtering preserves content without initial header coherence. -/
theorem actual {s t environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : InboundSite.Installed program environment fallback s)
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some [authority, vault, recipient])
    (geometry : Geometry vault recipient)
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    memReadPubkey t.mem vault.ownerPtr = memReadPubkey s.mem vault.ownerPtr ∧
      (∀ off : Nat, off < vault.dataLen.toNat →
        t.mem (vault.dataPtr + UInt64.ofNat off) = s.mem (vault.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundSite.success installed target length opcode run
  have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
  obtain ⟨owner, data⟩ := proposal marshaled resolved unique geometry executed
  have same (a : Ptr)
      (unchanged : commitCpiCalleeWritable s.mem
        (InboundRuntime.invocation s ix infos count seeds groups) post a = s.mem a) :
      t.mem a = s.mem a := by
    rw [frame]
    split
    · exact unchanged
    · rfl
  exact ⟨InboundCommit.key_agree _ _ _ (fun off h => same _ (owner off h)),
    fun off h => same _ (data off h)⟩

end VaultV1.Proofs.InboundContent
