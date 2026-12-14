import VaultV1.Proofs.InboundSigner

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.InboundWriteback

/-- Canonical three-account CPI resolution gives the actual callee header list. -/
theorem specs_three {mem : Ptr → UInt8} {inv : CpiInvocation}
    {authority vault recipient : CpiAccountInfo}
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup) :
    cpiCalleeAccSpecs mem inv =
      [cpiCalleeAccSpec mem inv authority, cpiCalleeAccSpec mem inv vault,
        cpiCalleeAccSpec mem inv recipient] := by
  simp only [cpiCalleeAccSpecs, resolved]
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique]
  rfl

/-- Readback for the final recipient uses the actual writeback implementation.
It requires writability, not Vault ownership: foreign-owned accounts may receive SOL. -/
theorem recipient_lamports {mem : Ptr → UInt8} {inv : CpiInvocation} {post : SvmState}
    {authority vault recipient : CpiAccountInfo}
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (writable : cpiMetaAllowsWrite mem inv recipient = true)
    (bound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (commitCpiCalleeWritable mem inv post) recipient.lamportsPtr =
      post.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2 + ABI.accLamportsOffset) := by
  have specs := specs_three resolved unique
  unfold commitCpiCalleeWritable
  rw [resolved]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique, specs]
  simp only [List.map_cons, List.map_nil, commitCpiCalleeWritableGo, cpiCalleeAccSpec,
    Bool.false_eq_true, ite_false]
  unfold commitOneCpiAccount
  simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false, bound, decide_true, ite_true]
  exact memReadU64_writeU64_same _ _ _

/-- Geometry excluding the bytes which an actual writable account commit can
patch. No post-state agreement or desired Vault effect is assumed. -/
def OutsideAccountWrites (info : CpiAccountInfo) (x : Ptr) : Prop :=
  ¬ inSpanNat info.ownerPtr 32 x ∧
  ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
  ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧
  ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
  ¬ inSpan info.lamportsPtr 8 x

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

theorem word_agree (m n : Ptr → UInt8) (p : Ptr)
    (bytes : ∀ k : Nat, k < 8 → m (p + UInt64.ofNat k) = n (p + UInt64.ofNat k)) :
    memReadU64 m p = memReadU64 n p := by
  have h0 := bytes 0 (by decide)
  have h1 := bytes 1 (by decide)
  have h2 := bytes 2 (by decide)
  have h3 := bytes 3 (by decide)
  have h4 := bytes 4 (by decide)
  have h5 := bytes 5 (by decide)
  have h6 := bytes 6 (by decide)
  have h7 := bytes 7 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [memReadU64, memReadU32, UInt64.add_assoc, UInt64.reduceAdd,
    h0, h1, h2, h3, h4, h5, h6, h7]

/-- Exact target-Vault debit word after the real three-account writeback. Later
recipient writes cannot corrupt it under explicit caller-buffer separation. -/
theorem vault_lamports {mem : Ptr → UInt8} {inv : CpiInvocation} {post : SvmState}
    {authority vault recipient : CpiAccountInfo}
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (writable : cpiMetaAllowsWrite mem inv vault = true)
    (bound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → OutsideAccountWrites recipient (vault.lamportsPtr + UInt64.ofNat k)) :
    memReadU64 (commitCpiCalleeWritable mem inv post) vault.lamportsPtr =
      post.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accLamportsOffset) := by
  have specs := specs_three resolved unique
  unfold commitCpiCalleeWritable
  rw [resolved]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ unique, specs]
  simp only [List.map_cons, List.map_nil, commitCpiCalleeWritableGo, cpiCalleeAccSpec,
    Bool.false_eq_true, ite_false]
  have last (current : Ptr → UInt8) (slot : Ptr) :
      memReadU64 (commitOneCpiAccount mem inv post slot recipient current) vault.lamportsPtr =
        memReadU64 current vault.lamportsPtr := by
    apply word_agree
    intro k hk
    exact one_outside mem current inv post slot recipient _ (separate k hk)
  rw [last]
  unfold commitOneCpiAccount
  simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false, bound, decide_true, ite_true]
  exact memReadU64_writeU64_same _ _ _

/-- Actual callee slot headers come from the resolved caller account descriptors. -/
theorem slot_fields {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {cs : SvmState} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (i : Fin 3) :
    ValidAccSlot cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val)
      (cpiCalleeAccSpec mem inv ([authority, vault, recipient][i.val]'i.isLt)) := by
  have layout := marshalCpiCalleeState_valid_input marshaled
  have specs := specs_three resolved unique
  have count : i.val < (cpiCalleeAccSpecs mem inv).length := by rw [specs]; exact i.isLt
  have slot := layout.slotsValid i.val count
  have same : (cpiCalleeAccSpecs mem inv)[i.val]'count =
      cpiCalleeAccSpec mem inv ([authority, vault, recipient][i.val]'i.isLt) := by
    simp only [specs]
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with eq | eq | eq <;> simp only [eq, List.getElem_cons_zero, List.getElem_cons_succ]
  rwa [same] at slot

/-- The actual withdrawal supplies callee writable flags and its exact transfer
accounting. Real CPI writeback then preserves the total of the two caller balance
words, without assuming the recipient is owned by the Vault program. -/
theorem withdrawal_conservation {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → OutsideAccountWrites recipient (vault.lamportsPtr + UInt64.ofNat k))
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    (memReadU64 next vault.lamportsPtr).toNat + (memReadU64 next recipient.lamportsPtr).toNat =
      (memReadU64 mem vault.lamportsPtr).toNat + (memReadU64 mem recipient.lamportsPtr).toNat := by
  have originalLayout := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨originalLayout.aboveAccLo, originalLayout.noWrap, originalLayout.lenLt64,
      originalLayout.numAccsEq, originalLayout.slotsValid, originalLayout.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, conditions, _, debit, credit, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  obtain ⟨_, _, _, _, vaultWrite, recipientWrite, _⟩ := conditions
  have v := slot_fields marshaled resolved unique ⟨1, by decide⟩
  have r := slot_fields marshaled resolved unique ⟨2, by decide⟩
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false,
    List.getElem_cons_succ, List.getElem_cons_zero] at v r
  have vWrite : cpiMetaAllowsWrite mem inv vault = true := by
    change cs.readU8 _ ≠ 0 at vaultWrite
    rw [v.2.2.1] at vaultWrite
    cases flag : cpiMetaAllowsWrite mem inv vault
    · simp only [flag, Bool.false_eq_true, ite_false] at vaultWrite
      exact False.elim (vaultWrite rfl)
    · rfl
  have rWrite : cpiMetaAllowsWrite mem inv recipient = true := by
    change cs.readU8 _ ≠ 0 at recipientWrite
    rw [r.2.2.1] at recipientWrite
    cases flag : cpiMetaAllowsWrite mem inv recipient
    · simp only [flag, Bool.false_eq_true, ite_false] at recipientWrite
      exact False.elim (recipientWrite rfl)
    · rfl
  have vBefore : Transfer.balance (mkCalleeState caller cs)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) = memReadU64 mem vault.lamportsPtr := v.2.2.2.2.2.2.1
  have rBefore : Transfer.balance (mkCalleeState caller cs)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2) = memReadU64 mem recipient.lamportsPtr := r.2.2.2.2.2.2.1
  rw [vBefore] at debit
  rw [rBefore] at credit
  dsimp only
  rw [vault_lamports resolved unique vWrite vaultBound separate,
    recipient_lamports resolved unique rWrite recipientBound]
  change (Transfer.balance post _).toNat + (Transfer.balance post _).toNat = _
  omega

theorem withdrawal_writable {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    cpiMetaAllowsWrite mem inv vault = true ∧ cpiMetaAllowsWrite mem inv recipient = true := by
  have originalLayout := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨originalLayout.aboveAccLo, originalLayout.noWrap, originalLayout.lenLt64,
      originalLayout.numAccsEq, originalLayout.slotsValid, originalLayout.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, conditions, _, _, _, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  obtain ⟨_, _, _, _, vaultWrite, recipientWrite, _⟩ := conditions
  have v := slot_fields marshaled resolved unique ⟨1, by decide⟩
  have r := slot_fields marshaled resolved unique ⟨2, by decide⟩
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false,
    List.getElem_cons_succ, List.getElem_cons_zero] at v r
  have vWrite : cpiMetaAllowsWrite mem inv vault = true := by
    change cs.readU8 _ ≠ 0 at vaultWrite
    rw [v.2.2.1] at vaultWrite
    cases flag : cpiMetaAllowsWrite mem inv vault
    · simp only [flag, Bool.false_eq_true, ite_false] at vaultWrite
      exact False.elim (vaultWrite rfl)
    · rfl
  have rWrite : cpiMetaAllowsWrite mem inv recipient = true := by
    change cs.readU8 _ ≠ 0 at recipientWrite
    rw [r.2.2.1] at recipientWrite
    cases flag : cpiMetaAllowsWrite mem inv recipient
    · simp only [flag, Bool.false_eq_true, ite_false] at recipientWrite
      exact False.elim (recipientWrite rfl)
    · rfl
  exact ⟨vWrite, rWrite⟩

end VaultV1.Proofs.InboundWriteback
