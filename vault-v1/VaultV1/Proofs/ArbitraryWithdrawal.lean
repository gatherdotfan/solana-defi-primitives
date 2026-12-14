import VaultV1.Proofs.ArbitraryWithdrawalFrame
import VaultV1.Proofs.WithdrawalAuthorization

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open VaultV1.Proofs.WithdrawalAuthorization
namespace VaultV1.Proofs.ArbitraryWithdrawal

/-- Actual authenticated signer and original-key/destination linkage for every
successful withdrawal, independently of the caller's metadata flags. -/
theorem authorization
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 3)
    (nondup : ∀ i, b.nonDup i = true)
    (run : withdraw ACC_MEM_LO b.sPre = .ok () post) :
    b.key ⟨0, by decide⟩ ∈ signers ∧ OriginalKey (b.acct ⟨1, by decide⟩).data (b.key ⟨0, by decide⟩) ∧
      byteArrayReadPubkey (b.acct ⟨1, by decide⟩).data 104 = b.key ⟨2, by decide⟩ := by
  obtain ⟨_, _, _, policy, _⟩ := Withdrawal.successful b.validInput
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  obtain ⟨_, _, _, signer, _, _, _, _, size, _, _, destination, keys⟩ := policy
  have ai := b.slot_info (i := ⟨0, by decide⟩) (nondup _)
  have vi := b.slot_info (i := ⟨1, by decide⟩) (nondup _)
  have ri := b.slot_info (i := ⟨2, by decide⟩) (nondup _)
  have signed : (b.key ⟨0, by decide⟩) ∈ signers := ai.2.2.2.2.2.2.2.1.mp signer
  have keyAuthority : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = (b.key ⟨0, by decide⟩) :=
    ai.2.2.2.1
  have keyRecipient : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = (b.key ⟨2, by decide⟩) :=
    ri.2.2.2.1
  have sizeExact : (b.acct ⟨1, by decide⟩).data.size = 144 := by
    have serializedSize := vi.2.2.2.2.2.2.1
    have bound := vi.2.1
    have h : UInt64.ofNat (b.acct ⟨1, by decide⟩).data.size = 144 :=
      serializedSize.symm.trans size
    have hn := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hn
    exact hn
  have field (off : UInt64) (fits : off.toNat + 32 ≤ 144) :
      byteArrayReadPubkey (b.acct ⟨1, by decide⟩).data off.toNat =
        readPubkey b.sPre (b.dataPtr 1 + off) := by
    exact pre_pubkey_eq b (i := ⟨1, by decide⟩) (nondup _) (by rw [sizeExact]; exact fits)
  have f8 := field 8 (by decide)
  have f40 := field 40 (by decide)
  have f72 := field 72 (by decide)
  have f104 := field 104 (by decide)
  simp only [UInt64.reduceToNat] at f8 f40 f72 f104
  refine ⟨signed, ?_, ?_⟩
  · unfold OriginalKey
    rw [f8, f40, f72]
    change (readPubkey b.sPre (b.dataPtr 1 + 8) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) ∨
      readPubkey b.sPre (b.dataPtr 1 + 40) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) ∨
      readPubkey b.sPre (b.dataPtr 1 + 72) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0))) at keys
    simpa only [keyAuthority] using keys
  · rw [f104]
    exact destination.trans keyRecipient

/-- Persistent effect of the real withdrawal; source authentication and both
amount equations are conclusions, not assumptions. -/
structure PersistentEffect (before after : Chain) (authority vault recipient : Pubkey)
    (signers : List Pubkey) (amount : Nat) : Prop where
  vaultLookup : after.accts vault = some (after.acctOrEmpty vault)
  vaultOwner : (after.acctOrEmpty vault).owner = (before.acctOrEmpty vault).owner
  vaultData : (after.acctOrEmpty vault).data = (before.acctOrEmpty vault).data
  vaultExecutable : (after.acctOrEmpty vault).executable = (before.acctOrEmpty vault).executable
  debit : (after.acctOrEmpty vault).lamports.toNat + amount = (before.acctOrEmpty vault).lamports.toNat
  positive : 0 < (after.acctOrEmpty vault).lamports.toNat
  recipientLookup : after.accts recipient = some (after.acctOrEmpty recipient)
  recipientOwner : (after.acctOrEmpty recipient).owner = (before.acctOrEmpty recipient).owner
  recipientData : (after.acctOrEmpty recipient).data = (before.acctOrEmpty recipient).data
  recipientExecutable : (after.acctOrEmpty recipient).executable = (before.acctOrEmpty recipient).executable
  credit : (after.acctOrEmpty recipient).lamports.toNat = (before.acctOrEmpty recipient).lamports.toNat + amount
  signed : authority ∈ signers
  original : OriginalKey (before.acctOrEmpty vault).data authority
  destination : byteArrayReadPubkey (before.acctOrEmpty vault).data 104 = recipient
  others : ∀ key old, before.accts key = some old → key ≠ vault → key ≠ recipient → after.accts key = some old

/-- Canonical serialization derives the exact complete persistent transfer,
including writable authorization metas, from an actual successful run. -/
theorem persistent_effect
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 3)
    (nondup : ∀ i, b.nonDup i = true)
    (run : withdraw ACC_MEM_LO b.sPre = .ok () post) :
    PersistentEffect c (commitTx c metas signers post)
      (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩) (b.key ⟨2, by decide⟩) signers
      (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat := by
  obtain ⟨_, b', _, vw, rw⟩ := WithdrawalNormalization.successful_bundle b.hB run
  have vaultWritable : WritableSlot b ⟨1, by decide⟩ := ⟨nondup _, vw.2⟩
  have recipientWritable : WritableSlot b ⟨2, by decide⟩ := ⟨nondup _, rw.2⟩
  obtain ⟨vFields, vData⟩ := WithdrawalAccountFrame.slot_commit b nondup ⟨1, by decide⟩ vaultWritable run
  obtain ⟨rFields, rData⟩ := WithdrawalAccountFrame.slot_commit b nondup ⟨2, by decide⟩ recipientWritable run
  obtain ⟨signed, original, destination⟩ := authorization b nondup run
  obtain ⟨_, _, _, _, _, debit, credit, _, positive, _⟩ := Withdrawal.successful b.validInput
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  have vOld := (b.slot_info (nondup ⟨1, by decide⟩)).2.2.2.2.2.1
  have rOld := (b.slot_info (nondup ⟨2, by decide⟩)).2.2.2.2.2.1
  change (post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset)).toNat + _ =
    (b.sPre.readU64 (b.slotPtr 1 + ABI.accLamportsOffset)).toNat at debit
  change (post.readU64 (b.slotPtr 2 + ABI.accLamportsOffset)).toNat =
    (b.sPre.readU64 (b.slotPtr 2 + ABI.accLamportsOffset)).toNat + _ at credit
  rw [vOld] at debit
  rw [rOld] at credit
  refine ⟨vFields.lookup, vFields.owner_eq, vData, vFields.executable_eq, ?_, ?_,
    rFields.lookup, rFields.owner_eq, rData, rFields.executable_eq, ?_,
    signed, original, destination, ?_⟩
  · rw [vFields.lamports_eq_read]; exact debit
  · rw [vFields.lamports_eq_read]; exact positive
  · rw [rFields.lamports_eq_read]; exact credit
  · intro key old present notVault notRecipient
    exact ArbitraryWithdrawalFrame.other_unchanged b nondup present notVault notRecipient run

/-- No metadata shape restrictions: successful execution itself constructs the
strict bundle and the complete persistent authenticated transfer effect. -/
theorem successful
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix program 3, (∀ i, b.nonDup i = true) ∧
      PersistentEffect c (commitTx c metas signers post)
        (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩) (b.key ⟨2, by decide⟩) signers
        (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat := by
  obtain ⟨_, b, nondup, _⟩ := WithdrawalNormalization.successful_bundle bounds run
  exact ⟨b, nondup, persistent_effect b nondup run⟩

end VaultV1.Proofs.ArbitraryWithdrawal
