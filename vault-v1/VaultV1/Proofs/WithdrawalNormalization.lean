import VaultV1.Proofs.CreationNormalization

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.WithdrawalNormalization

/-- Successful withdrawal derives its exact account count and strict canonical
slot representation from arbitrary caller metadata, including rejected aliases. -/
theorem successful_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    metas.length = 3 ∧ ∃ b : TxSlotBundle c metas signers ix program 3,
      (∀ i, b.nonDup i = true) ∧ WritableSlot b ⟨1, by decide⟩ ∧ WritableSlot b ⟨2, by decide⟩ := by
  have layout := bounds.valid_input program
  obtain ⟨count, _, _, policy, _⟩ := Withdrawal.successful layout
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  obtain ⟨nd0, nd1, nd2, _, writable1, writable2, _⟩ := policy
  have count' : metas.length = 3 := by simpa only [txAccSpecs_length] using count
  have nondup : ∀ i : Fin 3,
      ((txAccSpecs c metas signers)[i.val]'(by rw [count]; exact i.isLt)).isDup = false := by
    intro i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact nonDup_of_marker_on_validInput layout (by omega) nd0
    | 1, _ => exact nonDup_of_marker_on_validInput layout (by omega) nd1
    | 2, _ => exact nonDup_of_marker_on_validInput layout (by omega) nd2
  let b : TxSlotBundle c metas signers ix program 3 :=
    ⟨bounds, by omega, fun _ => true, fun i _ => nondup i⟩
  refine ⟨count', b, fun _ => rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · exact b.unpack_requireWritable_meta (err := Err.invalidAccountData) (i := ⟨1, by decide⟩) rfl
      ((requireWritable_ok_iff ..).mpr ⟨writable1, rfl⟩) |>.1
  · exact b.unpack_requireWritable_meta (err := Err.invalidAccountData) (i := ⟨2, by decide⟩) rfl
      ((requireWritable_ok_iff ..).mpr ⟨writable2, rfl⟩) |>.1

/-- Every public success uses exactly one of the two account shapes. No opcode,
argument count, account uniqueness, or requested writable flags are premises. -/
theorem public_success_shape {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    (metas.length = 8 ∧ createVault ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post ∧
      ∃ b : TxSlotBundle c metas signers ix program 8, ∀ i, b.nonDup i = true) ∨
    (metas.length = 3 ∧ withdraw ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post ∧
      ∃ b : TxSlotBundle c metas signers ix program 3, (∀ i, b.nonDup i = true) ∧
        WritableSlot b ⟨1, by decide⟩ ∧ WritableSlot b ⟨2, by decide⟩) := by
  obtain ⟨_, create | withdrawal⟩ := (Dispatch.success_iff (bounds.valid_input program)).mp run
  · obtain ⟨count, bundle⟩ := CreationNormalization.successful_bundle bounds create.2
    exact Or.inl ⟨count, create.2, bundle⟩
  · obtain ⟨count, bundle⟩ := successful_bundle bounds withdrawal.2
    exact Or.inr ⟨count, withdrawal.2, bundle⟩

end VaultV1.Proofs.WithdrawalNormalization
