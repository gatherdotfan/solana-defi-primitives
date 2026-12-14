import VaultV1.Proofs.InboundData
open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.InboundWriteback VaultV1.Proofs.InboundData
namespace VaultV1.Proofs.InboundOtherData

structure OwnGeometry (v : CpiAccountInfo) : Prop where
  ownerBound : v.ownerPtr.toNat + 32 ≤ 2 ^ 64
  infoBound : (v.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  lengthBound : (v.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64
  dataBound : v.dataPtr.toNat + v.dataLen.toNat ≤ 2 ^ 64
  lamportsBound : v.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  ownerAfter : ∀ x, inSpanNat v.ownerPtr 32 x →
    ¬ inSpanNat (v.infoPtr + 16) 8 x ∧
      ¬ inSpanNat (v.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat v.dataPtr v.dataLen.toNat x
  infoAfter : ∀ x, inSpanNat (v.infoPtr + 16) 8 x →
    ¬ inSpanNat (v.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat v.dataPtr v.dataLen.toNat x
  lengthAfter : ∀ x, inSpanNat (v.lamportsPtr + 8) 8 x → ¬ inSpanNat v.dataPtr v.dataLen.toNat x
  ownLamports : ∀ x, ImmutableByte v x → ¬ inSpan v.lamportsPtr 8 x

private theorem byte_inside (p : Ptr) (len off : Nat)
    (bound : p.toNat + len ≤ 2 ^ 64) (inside : off < len) :
    inSpanNat p len (p + UInt64.ofNat off) := by
  unfold inSpanNat
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Exact immutable output of one real account copy; callers below derive the
source bytes from actual withdrawal execution. -/
theorem one_immutable (mem : Ptr → UInt8) (inv : CpiInvocation) (post : SvmState)
    (slot : Ptr) (vault : CpiAccountInfo) (current : Ptr → UInt8)
    (writable : cpiMetaAllowsWrite mem inv vault = true)
    (geometry : OwnGeometry vault)
    (infoLength : memReadU64 mem (vault.infoPtr + 16) = vault.dataLen)
    (headerLength : memReadU64 mem (vault.lamportsPtr + 8) = vault.dataLen)
    (source : memReadBytes post.mem (AccountView.ownerPtr slot) 32 = memReadBytes mem vault.ownerPtr 32 ∧
      memReadBytes post.mem (slot + ABI.accDataLenOffset) 8 = u64ToLeBytes vault.dataLen ∧
      (∀ off : Nat, off < vault.dataLen.toNat → post.mem (AccountView.dataPtr slot + UInt64.ofNat off) =
        mem (vault.dataPtr + UInt64.ofNat off))) :
    let next := commitOneCpiAccount mem inv post slot vault current
    (∀ off : Nat, off < 32 → next (vault.ownerPtr + UInt64.ofNat off) =
      mem (vault.ownerPtr + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (vault.infoPtr + 16 + UInt64.ofNat off) =
      mem (vault.infoPtr + 16 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (vault.lamportsPtr + 8 + UInt64.ofNat off) =
      mem (vault.lamportsPtr + 8 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < vault.dataLen.toNat → next (vault.dataPtr + UInt64.ofNat off) =
      mem (vault.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨owner, length, data⟩ := source
  have infoBytes : memReadBytes post.mem
      (slot + ABI.accDataLenOffset) 8 =
      memReadBytes mem (vault.infoPtr + 16) 8 := by
    rw [length, memReadBytes_8_eq_u64ToLeBytes, infoLength]
  have headerBytes : memReadBytes post.mem
      (slot + ABI.accDataLenOffset) 8 =
      memReadBytes mem (vault.lamportsPtr + 8) 8 := by
    rw [length, memReadBytes_8_eq_u64ToLeBytes, headerLength]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off inside
    have within := byte_inside vault.ownerPtr 32 off geometry.ownerBound inside
    have tracked : ImmutableByte vault (vault.ownerPtr + UInt64.ofNat off) := Or.inl within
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
    have within := byte_inside (vault.infoPtr + 16) 8 off geometry.infoBound inside
    have tracked : ImmutableByte vault ((vault.infoPtr + 16) + UInt64.ofNat off) := Or.inr (Or.inl within)
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_outside _ _ _ _ _ _ (geometry.infoAfter _ within).2,
      memPatchRange_outside _ _ _ _ _ _ (geometry.infoAfter _ within).1,
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.infoBound inside]
    exact InboundDataFrame.bytes_equal _ _ _ _ _ infoBytes off inside
  · intro off inside
    have within := byte_inside (vault.lamportsPtr + 8) 8 off geometry.lengthBound inside
    have tracked : ImmutableByte vault ((vault.lamportsPtr + 8) + UInt64.ofNat off) := Or.inr (Or.inr (Or.inl within))
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_outside _ _ _ _ _ _ (geometry.lengthAfter _ within),
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.lengthBound inside]
    exact InboundDataFrame.bytes_equal _ _ _ _ _ headerBytes off inside
  · intro off inside
    have within := byte_inside vault.dataPtr vault.dataLen.toNat off geometry.dataBound inside
    have tracked : ImmutableByte vault (vault.dataPtr + UInt64.ofNat off) := Or.inr (Or.inr (Or.inr within))
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.dataBound inside]
    exact data off inside

/-- A recipient may itself be another Vault. Its complete immutable fields
survive the real writeback, without requiring Vault ownership of the recipient. -/
theorem recipient_immutable {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (geometry : OwnGeometry recipient)
    (infoLength : memReadU64 mem (recipient.infoPtr + 16) = recipient.dataLen)
    (headerLength : memReadU64 mem (recipient.lamportsPtr + 8) = recipient.dataLen)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    (∀ off : Nat, off < 32 → next (recipient.ownerPtr + UInt64.ofNat off) =
      mem (recipient.ownerPtr + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (recipient.infoPtr + 16 + UInt64.ofNat off) =
      mem (recipient.infoPtr + 16 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (recipient.lamportsPtr + 8 + UInt64.ofNat off) =
      mem (recipient.lamportsPtr + 8 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < recipient.dataLen.toNat → next (recipient.dataPtr + UInt64.ofNat off) =
      mem (recipient.dataPtr + UInt64.ofNat off)) := by
  have writable := (withdrawal_writable marshaled resolved unique run).2
  have source := InboundDataFrame.callee_fields_at marshaled resolved unique run ⟨2, by decide⟩
  have exactCopy (current : Ptr → UInt8) := one_immutable mem inv post
    (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2) recipient current writable geometry
      infoLength headerLength source
  have specs := specs_three resolved unique
  rw [specs] at exactCopy
  unfold commitCpiCalleeWritable
  rw [resolved]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique]
  simp only [List.map_cons, List.map_nil, commitCpiCalleeWritableGo, cpiCalleeAccSpec,
    Bool.false_eq_true, ite_false]
  exact exactCopy _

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

private theorem at_span (m n : Ptr → UInt8) (p : Ptr) (len : Nat)
    (same : ∀ off : Nat, off < len → m (p + UInt64.ofNat off) = n (p + UInt64.ofNat off))
    (x : Ptr) (inside : inSpanNat p len x) : m x = n x := by
  have offset : x.toNat - p.toNat < len := by unfold inSpanNat at inside; omega
  have address : p + UInt64.ofNat (x.toNat - p.toNat) = x := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by
      have bound := x.toNat_lt
      unfold inSpanNat at inside
      omega)]
    unfold inSpanNat at inside
    omega
  simpa only [address] using same (x.toNat - p.toNat) offset

/-- Authority buffers may also be writable. Their immutable fields survive
actual writeback, under separation from the two later account commits. -/
theorem authority_immutable {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (geometry : OwnGeometry authority)
    (infoLength : memReadU64 mem (authority.infoPtr + 16) = authority.dataLen)
    (headerLength : memReadU64 mem (authority.lamportsPtr + 8) = authority.dataLen)
    (separate : ∀ x, ImmutableByte authority x →
      OutsideAccountWrites vault x ∧ OutsideAccountWrites recipient x)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    ∀ x, ImmutableByte authority x → commitCpiCalleeWritable mem inv post x = mem x := by
  have source := InboundDataFrame.callee_fields_at marshaled resolved unique run ⟨0, by decide⟩
  have exactCopy (x : Ptr) (inside : ImmutableByte authority x) :
      commitOneCpiAccount mem inv post (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)
        authority mem x = mem x := by
    cases writable : cpiMetaAllowsWrite mem inv authority
    · simp only [commitOneCpiAccount, writable, Bool.not_false, ite_true]
    · obtain ⟨owner, info, header, data⟩ := one_immutable mem inv post
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) authority mem writable geometry
          infoLength headerLength source
      rcases inside with ownerSpan | infoSpan | headerSpan | dataSpan
      · exact at_span _ _ _ _ owner x ownerSpan
      · exact at_span _ _ _ _ info x infoSpan
      · exact at_span _ _ _ _ header x headerSpan
      · exact at_span _ _ _ _ data x dataSpan
  intro x inside
  have specs := specs_three resolved unique
  rw [specs] at exactCopy
  unfold commitCpiCalleeWritable
  rw [resolved]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique]
  simp only [List.map_cons, List.map_nil, commitCpiCalleeWritableGo, cpiCalleeAccSpec,
    Bool.false_eq_true, ite_false]
  rw [one_outside _ _ _ _ _ _ _ (separate x inside).2,
    one_outside _ _ _ _ _ _ _ (separate x inside).1]
  exact exactCopy x inside

end VaultV1.Proofs.InboundOtherData
