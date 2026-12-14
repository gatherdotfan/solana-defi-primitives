import VaultV1.Proofs.InboundDataFrame
open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.InboundWriteback
namespace VaultV1.Proofs.InboundData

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

/-- Immutable bytes include both ABI length representations. -/
def ImmutableByte (v : CpiAccountInfo) (x : Ptr) : Prop :=
  inSpanNat v.ownerPtr 32 x ∨ inSpanNat (v.infoPtr + 16) 8 x ∨
    inSpanNat (v.lamportsPtr + 8) 8 x ∨ inSpanNat v.dataPtr v.dataLen.toNat x

/-- Original caller-buffer geometry; no desired post-state is assumed. -/
structure Geometry (v recipient : CpiAccountInfo) : Prop where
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
  recipientOutside : ∀ x, ImmutableByte v x → OutsideAccountWrites recipient x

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

/-- Actual caller Vault owner, both length representations, and every data byte
are unchanged after a successful callee withdrawal and its real writeback. -/
theorem immutable {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (geometry : Geometry vault recipient)
    (infoLength : memReadU64 mem (vault.infoPtr + 16) = vault.dataLen)
    (headerLength : memReadU64 mem (vault.lamportsPtr + 8) = vault.dataLen)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    (∀ off : Nat, off < 32 → next (vault.ownerPtr + UInt64.ofNat off) =
      mem (vault.ownerPtr + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (vault.infoPtr + 16 + UInt64.ofNat off) =
      mem (vault.infoPtr + 16 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < 8 → next (vault.lamportsPtr + 8 + UInt64.ofNat off) =
      mem (vault.lamportsPtr + 8 + UInt64.ofNat off)) ∧
    (∀ off : Nat, off < vault.dataLen.toNat → next (vault.dataPtr + UInt64.ofNat off) =
      mem (vault.dataPtr + UInt64.ofNat off)) := by
  have writable := (withdrawal_writable marshaled resolved unique run).1
  obtain ⟨owner, length, data⟩ := InboundDataFrame.callee_fields marshaled resolved unique run
  have infoBytes : memReadBytes post.mem
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset) 8 =
      memReadBytes mem (vault.infoPtr + 16) 8 := by
    rw [length, memReadBytes_8_eq_u64ToLeBytes, infoLength]
  have headerBytes : memReadBytes post.mem
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset) 8 =
      memReadBytes mem (vault.lamportsPtr + 8) 8 := by
    rw [length, memReadBytes_8_eq_u64ToLeBytes, headerLength]
  refine ⟨?_, ?_, ?_, ?_⟩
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
    have within := byte_inside (vault.infoPtr + 16) 8 off geometry.infoBound inside
    have tracked : ImmutableByte vault ((vault.infoPtr + 16) + UInt64.ofNat off) := Or.inr (Or.inl within)
    apply actual_byte resolved unique _ (geometry.recipientOutside _ tracked)
    intro current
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
    apply actual_byte resolved unique _ (geometry.recipientOutside _ tracked)
    intro current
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
    apply actual_byte resolved unique _ (geometry.recipientOutside _ tracked)
    intro current
    unfold commitOneCpiAccount
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false,
      geometry.lamportsBound, decide_true, ite_true]
    rw [memWriteU64_outside _ _ _ _ geometry.lamportsBound (geometry.ownLamports _ tracked),
      memPatchRange_inside_of_lt _ _ _ _ _ _ geometry.dataBound inside]
    exact data off inside

/-- Word-level readback of the same actual immutable writes. -/
theorem fields {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (geometry : Geometry vault recipient)
    (infoLength : memReadU64 mem (vault.infoPtr + 16) = vault.dataLen)
    (headerLength : memReadU64 mem (vault.lamportsPtr + 8) = vault.dataLen)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    memReadPubkey next vault.ownerPtr = memReadPubkey mem vault.ownerPtr ∧
      memReadU64 next (vault.infoPtr + 16) = vault.dataLen ∧
      memReadU64 next (vault.lamportsPtr + 8) = vault.dataLen ∧
      (∀ off : Nat, off < vault.dataLen.toNat → next (vault.dataPtr + UInt64.ofNat off) =
        mem (vault.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨owner, info, header, data⟩ := immutable marshaled resolved unique geometry infoLength headerLength run
  refine ⟨?_, (word_agree _ _ _ info).trans infoLength,
    (word_agree _ _ _ header).trans headerLength, data⟩
  unfold memReadPubkey
  have word (off : Nat) (bound : off + 8 ≤ 32) :
      memReadU64 (commitCpiCalleeWritable mem inv post) (vault.ownerPtr + UInt64.ofNat off) =
        memReadU64 mem (vault.ownerPtr + UInt64.ofNat off) := by
    apply word_agree
    intro k hk
    have sum : vault.ownerPtr + UInt64.ofNat off + UInt64.ofNat k =
        vault.ownerPtr + UInt64.ofNat (off + k) := by
      rw [UInt64.add_assoc, UInt64.ofNat_add]
    rw [sum]
    exact owner (off + k) (by omega)
  have w0 := word 0 (by decide)
  have w8 := word 8 (by decide)
  have w16 := word 16 (by decide)
  have w24 := word 24 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at w0 w8 w16 w24
  rw [w0, w8, w16, w24]

end VaultV1.Proofs.InboundData
