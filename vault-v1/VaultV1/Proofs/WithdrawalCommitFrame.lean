import VaultV1.Proofs.WithdrawalTrace
import VaultV1.Proofs.WithdrawalAuthorization

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.WithdrawalCommitFrame
open WithdrawalTrace

/-! Persistent recipient credit and the complete account-database write boundary
for the actual withdrawal handler. Subsequent spending by the recipient is a
separate wallet operation, not a Vault invariant. -/

private theorem mutable_word_outside_field {p q x : Ptr} {sz : Nat}
    (pFit : p.toNat + 88 + sz < 2 ^ 64)
    (qFit : q.toNat + 88 < 2 ^ 64)
    (separate : p.toNat + 88 + sz ≤ q.toNat ∨ q.toNat + 88 ≤ p.toNat)
    (field : (p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨
      (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + sz)) :
    ¬ inSpan (Transfer.lamportPtr p) 8 x ∧ ¬ inSpan (Transfer.lamportPtr q) 8 x := by
  have hp : (Transfer.lamportPtr p).toNat = p.toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change p.toNat + 72 < 2 ^ 64; omega)]
    rfl
  have hq : (Transfer.lamportPtr q).toNat = q.toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change q.toNat + 72 < 2 ^ 64; omega)]
    rfl
  simp only [inSpan, hp, hq]
  change ¬ (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 72 + 8) ∧
    ¬ (q.toNat + 72 ≤ x.toNat ∧ x.toNat < q.toNat + 72 + 8)
  omega

/-- A successful serialized withdrawal credits the exact requested amount to
its recipient while preserving that account's owner, data and executable bit. -/
theorem recipient_commit
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    let c' := commitTx c (withdrawalMetas authority vault recipient) signers post
    c'.accts recipient = some (c'.acctOrEmpty recipient) ∧
    (c'.acctOrEmpty recipient).owner = (c.acctOrEmpty recipient).owner ∧
    (c'.acctOrEmpty recipient).data = (c.acctOrEmpty recipient).data ∧
    (c'.acctOrEmpty recipient).executable = (c.acctOrEmpty recipient).executable ∧
    (c'.acctOrEmpty recipient).lamports.toNat = (c.acctOrEmpty recipient).lamports.toNat +
      requestedAmount c program authority vault recipient signers ix := by
  let b := setup.slots
  have nv : b.nonDup ⟨2, by decide⟩ = true := rfl
  have nr : b.nonDup ⟨1, by decide⟩ = true := rfl
  have vInfo := b.slot_info nv
  have rInfo := b.slot_info nr
  dsimp only at vInfo rInfo
  have hSeparate := TxCommitFrame.slotDisjoint (b := b)
    (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide) nv nr
  dsimp only [SlotDisjoint] at hSeparate
  obtain ⟨_, _, _, _, _, _, credit, _, _, frame⟩ :=
    Withdrawal.successful setup.slots.validInput
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  have dataFrame (x : Ptr)
      (field : ((b.slotPtr 2).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr 2).toNat + 72) ∨
        ((b.slotPtr 2).toNat + 80 ≤ x.toNat ∧
          x.toNat < (b.slotPtr 2).toNat + 88 + (b.acct ⟨2, by decide⟩).data.size)) :
      post.mem x = b.sPre.mem x := by
    have outside := mutable_word_outside_field
      (p := b.slotPtr 2) (q := b.slotPtr 1) (sz := (b.acct ⟨2, by decide⟩).data.size)
      (by have bound := vInfo.2.1; omega) (by have bound := rInfo.2.1; omega)
      (by omega) field
    exact frame x (by have lower := vInfo.1; omega) outside.2 outside.1
  have ownerNat : (AccountView.ownerPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 40 :=
    ownerPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have lenNat : (b.slotPtr 2 + ABI.accDataLenOffset).toNat = (b.slotPtr 2).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by change (b.slotPtr 2).toNat + 80 < 2 ^ 64; have bound := vInfo.2.1; omega)]
    rfl
  have ownerSame : readPubkey post (AccountView.ownerPtr (b.slotPtr 2)) =
      readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 2)) := by
    apply readPubkey_eq_of_memEqRange
    · rw [ownerNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      left
      unfold inSpan at inside
      change (AccountView.ownerPtr (b.slotPtr 2)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr (b.slotPtr 2)).toNat + 32 at inside
      rw [ownerNat] at inside
      omega
  have lenSame : post.readU64 (b.slotPtr 2 + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr 2 + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange
    · rw [lenNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      right
      unfold inSpan at inside
      change (b.slotPtr 2 + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 2 + ABI.accDataLenOffset).toNat + 8 at inside
      rw [lenNat] at inside
      omega
  have writable : WritableSlot b ⟨2, by decide⟩ := by
    constructor
    · exact nv
    · simp [TxSlotBundle.key, TxSlotBundle.accMeta, withdrawalMetas, metaIsWritable]
  have readback := readback_of_fields writable
    (ownerSame.trans vInfo.2.2.2.2.1)
    (by rw [lenSame, vInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        have bound := vInfo.2.1
        omega)
  have dataNat : (b.dataPtr 2).toNat = (b.slotPtr 2).toNat + 88 :=
    dataPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have dataSame : readByteArray post (b.dataPtr 2) (b.acct ⟨2, by decide⟩).data.size =
      (b.acct ⟨2, by decide⟩).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside]
    have addrNat : (b.dataPtr 2 + UInt64.ofNat off).toNat = (b.slotPtr 2).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [dataNat]; have bound := vInfo.2.1; omega), dataNat]
    rw [dataFrame _ (Or.inr (by rw [addrNat]; omega))]
    exact vInfo.2.2.2.2.2.2.2.2.2 off inside
  have oldBalance : Transfer.balance b.sPre (b.slotPtr 2) = (b.acct ⟨2, by decide⟩).lamports :=
    vInfo.2.2.2.2.2.1
  change (Transfer.balance post (b.slotPtr 2)).toNat =
    (Transfer.balance b.sPre (b.slotPtr 2)).toNat + _ at credit
  rw [oldBalance] at credit
  have readLamports : ((commitTx c (withdrawalMetas authority vault recipient) signers post).acctOrEmpty recipient).lamports =
      post.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) := readback.lamports_eq_read
  refine ⟨readback.lookup, readback.owner_eq, readback.data_eq.trans dataSame,
    readback.executable_eq, ?_⟩
  rw [readLamports]
  exact credit

/-- Every account other than the two writable transfer accounts is unchanged,
including absent accounts and the authorization key itself. -/
theorem other_account_unchanged
    (c : Chain) (authority vault recipient : Pubkey) (signers : List Pubkey)
    (post : SvmState) (key : Pubkey) (notVault : key ≠ vault) (notRecipient : key ≠ recipient) :
    (commitTx c (withdrawalMetas authority vault recipient) signers post).accts key = c.accts key := by
  apply commitTx_readOnly_eq
  simp [metaIsWritable, withdrawalMetas, Ne.symm notVault, Ne.symm notRecipient]

/-- The two persistent balances conserve their total after every successful
actual withdrawal; the amount is read from the serialized instruction. -/
theorem persistent_conservation
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    let c' := commitTx c (withdrawalMetas authority vault recipient) signers post
    (c'.acctOrEmpty vault).lamports.toNat + (c'.acctOrEmpty recipient).lamports.toNat =
      (c.acctOrEmpty vault).lamports.toNat + (c.acctOrEmpty recipient).lamports.toNat := by
  obtain ⟨_, _, _, _, debit, _⟩ := withdrawal_commit setup run
  obtain ⟨_, _, _, _, credit⟩ := recipient_commit setup run
  change ((commitTx c (withdrawalMetas authority vault recipient) signers post).acctOrEmpty vault).lamports.toNat
    + requestedAmount c program authority vault recipient signers ix =
      (c.acctOrEmpty vault).lamports.toNat at debit
  dsimp only
  omega

/-- Public dispatch cannot select creation under the three-account withdrawal
ABI, so every successful public call is the actual withdrawal handler. -/
theorem public_run_is_withdrawal
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post := by
  obtain ⟨_, create | withdrawal⟩ := (Dispatch.success_iff setup.slots.validInput).mp run
  · rw [WithdrawalAuthorization.creation_rejected setup] at create
    cases create.2
  · exact withdrawal.2

/-- The public serialize/run/commit operation has a single authenticated
destination, an exact amount, and no account-database effects elsewhere.
Transaction fees and later recipient spending belong to the external runtime. -/
theorem public_transfer
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    let c' := executeChainTxn c program entrypoint (withdrawalMetas authority vault recipient) signers ix
    let amount := requestedAmount c program authority vault recipient signers ix
    authority ∈ signers ∧
    WithdrawalAuthorization.OriginalKey (c.acctOrEmpty vault).data authority ∧
    byteArrayReadPubkey (c.acctOrEmpty vault).data 104 = recipient ∧
    (c'.acctOrEmpty vault).lamports.toNat + amount = (c.acctOrEmpty vault).lamports.toNat ∧
    (c'.acctOrEmpty recipient).lamports.toNat = (c.acctOrEmpty recipient).lamports.toNat + amount ∧
    ∀ key, key ≠ vault → key ≠ recipient → c'.accts key = c.accts key := by
  have withdrawal := public_run_is_withdrawal setup run
  obtain ⟨signed, original, fixed⟩ := WithdrawalAuthorization.successful setup withdrawal
  obtain ⟨_, _, _, _, debit, _⟩ := withdrawal_commit setup withdrawal
  obtain ⟨_, _, _, _, credit⟩ := recipient_commit setup withdrawal
  simp only [executeChainTxn, run]
  exact ⟨signed, original, fixed, debit, credit,
    other_account_unchanged c authority vault recipient signers post⟩

end VaultV1.Proofs.WithdrawalCommitFrame
