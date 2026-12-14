import VaultV1.Proofs.WithdrawalAccountFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.ArbitraryWithdrawalFrame

private theorem full_field_outside_lamports
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey}
    (b : TxSlotBundle c metas signers ix program 3) (i j : Fin 3)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (ne : i ≠ j) (x : Ptr)
    (field : (b.slotPtr i.val).toNat + 40 ≤ x.toNat ∧
      x.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size) :
    ¬ inSpan (Transfer.lamportPtr (b.slotPtr j.val)) 8 x := by
  have jBound := (b.slot_info nj).2.1
  have j72 : (Transfer.lamportPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change (b.slotPtr j.val).toNat + 72 < 2 ^ 64; omega)]
    rfl
  have separate := slotDisjoint ne ni nj
  dsimp only [SlotDisjoint] at separate
  simp only [inSpan, j72, UInt64.reduceToNat]
  omega

/-- Withdrawal changes no existing account outside its actual two transfer
keys, even when the caller marks the authority writable. -/
theorem other_unchanged
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 3)
    (nondup : ∀ i, b.nonDup i = true)
    (present : c.accts tracked = some old)
    (notVault : tracked ≠ b.key ⟨1, by decide⟩)
    (notRecipient : tracked ≠ b.key ⟨2, by decide⟩)
    (run : withdraw ACC_MEM_LO b.sPre = .ok () post) :
    (commitTx c metas signers post).accts tracked = some old := by
  obtain ⟨count, _, _, _, _, _, _, _, _, frame⟩ := Withdrawal.successful b.validInput
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  rw [TxSlotBundle.specs, txAccSpecs_length] at count
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix program post tracked old b.hB present
  intro j hj key _
  dsimp only
  let i : Fin 3 := ⟨j, by omega⟩
  have key' : b.key i = tracked := key
  have oldEq : b.acct i = old := by
    change c.acctOrEmpty (b.key i) = old
    simp only [Chain.acctOrEmpty, key', present]
  have info := b.slot_info (nondup i)
  dsimp only at info
  have n40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
    u64_add_toNat_noWrap (by change (b.slotPtr i.val).toNat + 40 < 2 ^ 64; have := info.2.1; omega)
  intro x inside
  change (b.slotPtr i.val + 40).toNat ≤ x.toNat ∧
    x.toNat < (b.slotPtr i.val + 40).toNat + (48 + old.data.size) at inside
  rw [n40, ← oldEq] at inside
  apply frame x (by have := info.1; omega)
  · apply full_field_outside_lamports b i ⟨1, by decide⟩ (nondup i) (nondup _) ?_ x (by omega)
    intro eq
    exact notVault (key'.symm.trans (congrArg b.key eq))
  · apply full_field_outside_lamports b i ⟨2, by decide⟩ (nondup i) (nondup _) ?_ x (by omega)
    intro eq
    exact notRecipient (key'.symm.trans (congrArg b.key eq))

/-- Exact non-target persistent effect for arbitrary successful withdrawal
metadata: immutable fields are preserved, and any balance change is the exact
recipient credit. Neither readonly-authority flags nor nonaliasing are assumed. -/
theorem successful_other_effect
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : c.accts tracked = some old)
    (different : ∀ second ∈ metas[1]?, tracked ≠ second.key)
    (run : withdraw ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    ∃ updated, (commitTx c metas signers post).accts tracked = some updated ∧
      updated.owner = old.owner ∧ updated.data = old.data ∧ updated.executable = old.executable ∧
      updated.lamports.toNat = old.lamports.toNat +
        (if (metas[2]?).map TxAccMeta.key = some tracked then
          ((serializeTx c metas signers ix program).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)).toNat else 0) := by
  obtain ⟨count, b, nondup, _, recipientWritable⟩ := WithdrawalNormalization.successful_bundle bounds run
  have notVault : tracked ≠ b.key ⟨1, by decide⟩ := by
    apply different (b.accMeta ⟨1, by decide⟩)
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have recipientMeta : (metas[2]?).map TxAccMeta.key = some (b.key ⟨2, by decide⟩) := by
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  by_cases receives : tracked = b.key ⟨2, by decide⟩
  · obtain ⟨fields, data⟩ := WithdrawalAccountFrame.slot_commit b nondup ⟨2, by decide⟩ recipientWritable run
    have original : b.acct ⟨2, by decide⟩ = old := by
      change c.acctOrEmpty (b.key ⟨2, by decide⟩) = old
      simp only [Chain.acctOrEmpty, ← receives, present]
    obtain ⟨_, _, _, _, _, _, credit, _⟩ := Withdrawal.successful b.validInput
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
    have oldBalance := (b.slot_info (nondup ⟨2, by decide⟩)).2.2.2.2.2.1
    change (Transfer.balance post (b.slotPtr 2)).toNat =
      (b.sPre.readU64 (b.slotPtr 2 + ABI.accLamportsOffset)).toNat + _ at credit
    rw [oldBalance, original] at credit
    refine ⟨_, by simpa only [receives] using fields.lookup,
      fields.owner_eq.trans (congrArg ChainAcct.owner original), data.trans (congrArg ChainAcct.data original),
      fields.executable_eq.trans (congrArg ChainAcct.executable original), ?_⟩
    rw [fields.lamports_eq_read, recipientMeta, ← receives]
    simpa only [ite_true, Transfer.balance, Transfer.lamportPtr, TxSlotBundle.sPre, TxSlotBundle.specs] using credit
  · have unchanged := other_unchanged b nondup present notVault receives run
    refine ⟨old, unchanged, rfl, rfl, rfl, ?_⟩
    rw [recipientMeta]
    simp only [Option.some.injEq, Ne.symm receives, ite_false, Nat.add_zero]

/-- All outcomes of arbitrary three-account public calls targeting another
account preserve the existing tracked account's immutable fields and cannot
debit it. Duplicate entries, malformed instructions and failed checks roll back. -/
theorem public_three_other_effect
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix) (count : metas.length = 3)
    (present : c.accts tracked = some old)
    (different : ∀ second ∈ metas[1]?, tracked ≠ second.key) :
    ∃ updated, (executeChainTxn c program entrypoint metas signers ix).accts tracked = some updated ∧
      updated.owner = old.owner ∧ updated.data = old.data ∧ updated.executable = old.executable ∧
      old.lamports.toNat ≤ updated.lamports.toNat := by
  change ∃ updated, (match entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
    | .ok () post => commitTx c metas signers post | .err _ _ => c).accts tracked = some updated ∧ _
  cases run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
  | err code post => exact ⟨old, present, rfl, rfl, rfl, Nat.le_refl _⟩
  | ok result post =>
    cases result
    obtain create | withdrawal := WithdrawalNormalization.public_success_shape bounds run
    · omega
    · obtain ⟨updated, lookup, owner, data, executable, balance⟩ :=
        successful_other_effect bounds present different withdrawal.2.1
      exact ⟨updated, lookup, owner, data, executable, by omega⟩

end VaultV1.Proofs.ArbitraryWithdrawalFrame
