import VaultV1.Proofs.CreateCommit
import VaultV1.Proofs.WithdrawalAuthorization
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.TypedIx

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace
namespace VaultV1.Proofs.CreatedWithdrawal

private theorem serialized_executable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix program n) (i : Fin n) (nondup : b.nonDup i = true) :
    b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) =
      if (b.acct i).executable then 1 else 0 := by
  have valid := b.validInput.slotsValid i.val
    (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)
  unfold ValidAccSlot at valid
  have nd := b.hNonDup i nondup
  change (b.specs[i.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false at nd
  rw [nd] at valid
  simp only [Bool.false_eq_true, ↓reduceIte] at valid
  have fields := txAccSpecs_nonDup_fields c metas signers (Nat.lt_of_lt_of_le i.isLt b.hLen) nd
  exact valid.2.2.2.1.trans fields.2.2.2.2.2.1

/-- A created persistent Vault supplies every validation condition when one of
its original keys signs a canonical withdrawal transaction. -/
theorem validation_from_created {c : Chain} {program authority vault recipient keyA keyB keyC : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {balance : UInt64}
    (created : Create.CreatedVault c program vault recipient keyA keyB keyC balance false)
    (setup : Setup c program authority vault recipient signers ix)
    (signed : authority ∈ signers)
    (original : authority = keyA ∨ authority = keyB ∨ authority = keyC) :
    let b := setup.slots
    WithdrawalValidation.Conditions b.sPre (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr := by
  let b := setup.slots
  have ai := b.slot_info (i := ⟨0, by decide⟩) (by rfl)
  have vi := b.slot_info (i := ⟨1, by decide⟩) (by rfl)
  have ri := b.slot_info (i := ⟨2, by decide⟩) (by rfl)
  have size : (b.acct ⟨1, by decide⟩).data.size = 144 := created.length
  have keyAuthority : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = authority := ai.2.2.2.1
  have keyVault : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = vault := vi.2.2.2.1
  have keyRecipient : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = recipient := ri.2.2.2.1
  have field (off : UInt64) (fits : off.toNat + 32 ≤ 144) :
      byteArrayReadPubkey (c.acctOrEmpty vault).data off.toNat =
        readPubkey b.sPre (b.dataPtr 1 + off) :=
    pre_pubkey_eq b (i := ⟨1, by decide⟩) (by rfl) (by rw [size]; exact fits)
  have f8 := field 8 (by decide)
  have f40 := field 40 (by decide)
  have f72 := field 72 (by decide)
  have f104 := field 104 (by decide)
  simp only [UInt64.reduceToNat] at f8 f40 f72 f104
  have magicField : byteArrayReadU64 (c.acctOrEmpty vault).data 0 =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1)) := by
    change byteArrayReadU64 (b.acct ⟨1, by decide⟩).data 0 = _
    simpa only [TxSlotBundle.dataPtr, UInt64.reduceToNat, UInt64.add_zero] using
      pre_u64_eq b (i := ⟨1, by decide⟩) (off := 0) (by rfl) (by rw [size]; decide)
  have ex := serialized_executable b ⟨1, by decide⟩ (by rfl)
  have executable : (b.acct ⟨1, by decide⟩).executable = false := created.executable
  rw [executable] at ex
  have vaultWritable : metaIsWritable (withdrawalMetas authority vault recipient) vault = true := by
    simp [metaIsWritable, withdrawalMetas]
  have recipientWritable : metaIsWritable (withdrawalMetas authority vault recipient) recipient = true := by
    simp [metaIsWritable, withdrawalMetas]
  have different : vault ≠ recipient := by
    have keys := setup.keys
    simp [withdrawalMetas] at keys
    exact keys.2
  refine ⟨ai.2.2.1, vi.2.2.1, ri.2.2.1,
    ai.2.2.2.2.2.2.2.1.mpr signed,
    vi.2.2.2.2.2.2.2.2.1.mpr vaultWritable,
    ri.2.2.2.2.2.2.2.2.1.mpr recipientWritable,
    ?_, ex, ?_, magicField.symm.trans created.discriminator, ?_, ?_, ?_⟩
  · exact (vi.2.2.2.2.1.trans created.owner).trans b.lift_progId.symm
  · exact vi.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat size)
  · rw [keyVault, keyRecipient]; exact different
  · exact f104.symm.trans (created.recipient.trans keyRecipient.symm)
  · rcases original with a | b' | cc
    · exact Or.inl (f8.symm.trans (created.keyA.trans (a.symm.trans keyAuthority.symm)))
    · exact Or.inr (Or.inl (f40.symm.trans (created.keyB.trans (b'.symm.trans keyAuthority.symm))))
    · exact Or.inr (Or.inr (f72.symm.trans (created.keyC.trans (cc.symm.trans keyAuthority.symm))))

/-- A signed exact request within the current reserve and recipient capacity
constructively executes both the actual withdrawal handler and public dispatch.
Authorization is derived from persistent creation fields, not assumed policy. -/
theorem public_succeeds {c : Chain} {program authority vault recipient keyA keyB keyC : Pubkey}
    {signers : List Pubkey} {balance : UInt64} (amount : UInt64)
    (created : Create.CreatedVault c program vault recipient keyA keyB keyC balance false)
    (setup : Setup c program authority vault recipient signers (TxBuilderAuto.mkIxU8U64 1 amount))
    (signed : authority ∈ signers)
    (original : authority = keyA ∨ authority = keyB ∨ authority = keyC)
    (supported : SupportedRent c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits)
    (enough : amount.toNat ≤ balance.toNat)
    (storage : effectiveReserve c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits ≤ balance.toNat - amount.toNat)
    (room : (c.acctOrEmpty recipient).lamports.toNat + amount.toNat < 2 ^ 64) :
    ∃ post,
      withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient) signers
        (TxBuilderAuto.mkIxU8U64 1 amount) program) = .ok () post ∧
      entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient) signers
        (TxBuilderAuto.mkIxU8U64 1 amount) program) = .ok () post := by
  let b := setup.slots
  have layout : ValidSerializedInput b.sPre ACC_MEM_LO b.specs 9 := by
    simpa only [TxBuilderAuto.mkIxU8U64_size, UInt64.reduceOfNat] using b.validInput
  have count : b.specs.length = 3 := by rw [TxSlotBundle.specs, txAccSpecs_length]; rfl
  have opcode : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 1 := by
    have read := serializeTx_ix_byte c (withdrawalMetas authority vault recipient) signers
      (TxBuilderAuto.mkIxU8U64 1 amount) program setup.bounds.2.2 (i := 0) (by simp)
    simpa only [UInt64.reduceOfNat, UInt64.add_zero, TxBuilderAuto.mkIxU8U64_tag,
      SvmState.readU8, TxSlotBundle.sPre, TxSlotBundle.specs, b] using read
  have amountRead : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = amount := by
    have read := serializeTx_ix_readU64 (progId := program) setup.bounds (s := b.sPre)
      (fun _ _ => rfl) (off := 1) (by simp)
    simpa only [UInt64.reduceOfNat, TxBuilderAuto.mkIxU8U64_arg, TxSlotBundle.specs] using read
  have policy := validation_from_created created setup signed original
  have policy' : WithdrawalValidation.Conditions b.sPre (accPtr ACC_MEM_LO b.specs 0)
      (accPtr ACC_MEM_LO b.specs 1) (accPtr ACC_MEM_LO b.specs 2)
      (afterAccsPtr ACC_MEM_LO b.specs + 8 + 9) := by
    simpa only [TxSlotBundle.progIdPtr, TxSlotBundle.slotPtr, TxBuilderAuto.mkIxU8U64_size, UInt64.reduceOfNat, b] using policy
  have vi := b.slot_info (i := ⟨1, by decide⟩) (by rfl)
  have ri := b.slot_info (i := ⟨2, by decide⟩) (by rfl)
  have vaultBalance : Transfer.balance b.sPre (b.slotPtr 1) = balance :=
    vi.2.2.2.2.2.1.trans created.lamports
  have recipientBalance : Transfer.balance b.sPre (b.slotPtr 2) = (c.acctOrEmpty recipient).lamports :=
    ri.2.2.2.2.2.1
  obtain ⟨post, run⟩ := Withdrawal.succeeds b.sPre ACC_MEM_LO b.specs layout count opcode policy'
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) supported
    (by change _ ≤ (Transfer.balance b.sPre (b.slotPtr 1)).toNat; rw [amountRead, vaultBalance]; exact enough)
    (by change _ ≤ (Transfer.balance b.sPre (b.slotPtr 1)).toNat - _; rw [amountRead, vaultBalance]; exact storage)
    (by change (Transfer.balance b.sPre (b.slotPtr 2)).toNat + _ < _; rw [amountRead, recipientBalance]; exact room)
  exact ⟨post, run, (Dispatch.withdrawal layout opcode).trans run⟩

/-- A real committed withdrawal keeps the creation identities and format,
changes the balance by the exact amount, and leaves a positive reserve. -/
theorem committed_preserves_created {c : Chain} {program authority vault recipient keyA keyB keyC : Pubkey}
    {signers : List Pubkey} {balance amount : UInt64} {post : SvmState}
    (created : Create.CreatedVault c program vault recipient keyA keyB keyC balance false)
    (setup : Setup c program authority vault recipient signers (TxBuilderAuto.mkIxU8U64 1 amount))
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient) signers
      (TxBuilderAuto.mkIxU8U64 1 amount) program) = .ok () post) :
    Create.CreatedVault (commitTx c (withdrawalMetas authority vault recipient) signers post)
      program vault recipient keyA keyB keyC (balance - amount) false ∧
      0 < (balance - amount).toNat := by
  let b := setup.slots
  have amountRead : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = amount := by
    have read := serializeTx_ix_readU64 (progId := program) setup.bounds (s := b.sPre)
      (fun _ _ => rfl) (off := 1) (by simp)
    simpa only [UInt64.reduceOfNat, TxBuilderAuto.mkIxU8U64_arg, TxSlotBundle.specs] using read
  obtain ⟨lookup, owner, data, executable, debit, positive⟩ := withdrawal_commit setup run
  change ((commitTx c (withdrawalMetas authority vault recipient) signers post).acctOrEmpty vault).lamports.toNat +
    (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat = (c.acctOrEmpty vault).lamports.toNat at debit
  rw [amountRead, created.lamports] at debit
  have enough : amount ≤ balance := UInt64.le_iff_toNat_le.mpr (by omega)
  have exactBalance : ((commitTx c (withdrawalMetas authority vault recipient) signers post).acctOrEmpty vault).lamports =
      balance - amount := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le balance amount enough]
    omega
  refine ⟨⟨lookup, owner.trans created.owner, ?_, ?_, ?_, ?_, ?_, ?_, exactBalance,
    executable.trans created.executable⟩, ?_⟩
  · rw [data]; exact created.length
  · rw [data]; exact created.discriminator
  · rw [data]; exact created.keyA
  · rw [data]; exact created.keyB
  · rw [data]; exact created.keyC
  · rw [data]; exact created.recipient
  · rw [exactBalance] at positive
    exact positive

/-- Constructive public withdrawal followed by the real persistent commit. -/
theorem public_succeeds_and_commits {c : Chain} {program authority vault recipient keyA keyB keyC : Pubkey}
    {signers : List Pubkey} {balance : UInt64} (amount : UInt64)
    (created : Create.CreatedVault c program vault recipient keyA keyB keyC balance false)
    (setup : Setup c program authority vault recipient signers (TxBuilderAuto.mkIxU8U64 1 amount))
    (signed : authority ∈ signers)
    (original : authority = keyA ∨ authority = keyB ∨ authority = keyC)
    (supported : SupportedRent c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits)
    (enough : amount.toNat ≤ balance.toNat)
    (storage : effectiveReserve c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits ≤ balance.toNat - amount.toNat)
    (room : (c.acctOrEmpty recipient).lamports.toNat + amount.toNat < 2 ^ 64) :
    ∃ post,
      entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient) signers
        (TxBuilderAuto.mkIxU8U64 1 amount) program) = .ok () post ∧
      Create.CreatedVault (commitTx c (withdrawalMetas authority vault recipient) signers post)
        program vault recipient keyA keyB keyC (balance - amount) false ∧
      0 < (balance - amount).toNat := by
  obtain ⟨post, run, publicRun⟩ := public_succeeds amount created setup signed original supported enough storage room
  have committed := committed_preserves_created created setup run
  exact ⟨post, publicRun, committed.1, committed.2⟩

end VaultV1.Proofs.CreatedWithdrawal
