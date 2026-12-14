import VaultV1.Proofs.WithdrawalNormalization

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.WithdrawalAccountFrame

private theorem field_outside_lamports
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix program n) (i j : Fin n)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (x : Ptr)
    (field : ((b.slotPtr i.val).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 72) ∨
      ((b.slotPtr i.val).toNat + 80 ≤ x.toNat ∧
        x.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size)) :
    ¬ inSpan (Transfer.lamportPtr (b.slotPtr j.val)) 8 x := by
  have jBound := (b.slot_info nj).2.1
  have j72 : (Transfer.lamportPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change (b.slotPtr j.val).toNat + 72 < 2 ^ 64; omega)]
    rfl
  simp only [inSpan, j72, UInt64.reduceToNat]
  by_cases same : i = j
  · subst j; omega
  · have separate := slotDisjoint same ni nj
    dsimp only [SlotDisjoint] at separate
    omega

/-- The actual withdrawal frame preserves all immutable fields of ANY canonical
writable slot, including a writable authorization account. This API does not
restrict the caller to the convenience client's readonly authority meta. -/
theorem slot_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 3)
    (nondup : ∀ i, b.nonDup i = true) (i : Fin 3)
    (writable : WritableSlot b i)
    (run : withdraw ACC_MEM_LO b.sPre = .ok () post) :
    SlotReadback b post i ∧
      ((commitTx c metas signers post).acctOrEmpty (b.key i)).data = (b.acct i).data := by
  have vInfo := b.slot_info (nondup i)
  dsimp only at vInfo
  obtain ⟨_, _, _, _, _, _, _, _, _, frame⟩ :=
    Withdrawal.successful b.validInput
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  have dataFrame (x : Ptr)
      (field : ((b.slotPtr i.val).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 72) ∨
        ((b.slotPtr i.val).toNat + 80 ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size)) :
      post.mem x = b.sPre.mem x := by
    exact frame x (by have lower := vInfo.1; omega)
      (field_outside_lamports b i ⟨1, by decide⟩ (nondup i) (nondup _) x field)
      (field_outside_lamports b i ⟨2, by decide⟩ (nondup i) (nondup _) x field)
  have ownerNat : (AccountView.ownerPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 40 :=
    ownerPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have lenNat : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by change (b.slotPtr i.val).toNat + 80 < 2 ^ 64; have bound := vInfo.2.1; omega)]
    rfl
  have ownerSame : readPubkey post (AccountView.ownerPtr (b.slotPtr i.val)) =
      readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i.val)) := by
    apply readPubkey_eq_of_memEqRange
    · rw [ownerNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      left
      unfold inSpan at inside
      change (AccountView.ownerPtr (b.slotPtr i.val)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr (b.slotPtr i.val)).toNat + 32 at inside
      rw [ownerNat] at inside
      omega
  have lenSame : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange
    · rw [lenNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      right
      unfold inSpan at inside
      change (b.slotPtr i.val + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr i.val + ABI.accDataLenOffset).toNat + 8 at inside
      rw [lenNat] at inside
      omega
  have readback := readback_of_fields writable
    (ownerSame.trans vInfo.2.2.2.2.1)
    (by rw [lenSame, vInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        have bound := vInfo.2.1
        omega)
  have dataNat : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have dataSame : readByteArray post (b.dataPtr i.val) (b.acct i).data.size =
      (b.acct i).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside]
    have addrNat : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.slotPtr i.val).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [dataNat]; have bound := vInfo.2.1; omega), dataNat]
    rw [dataFrame _ (Or.inr (by rw [addrNat]; omega))]
    exact vInfo.2.2.2.2.2.2.2.2.2 off inside
  exact ⟨readback, readback.data_eq.trans dataSame⟩

end VaultV1.Proofs.WithdrawalAccountFrame
