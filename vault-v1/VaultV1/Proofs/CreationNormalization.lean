import VaultV1.Proofs.OtherCreationFrame

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.CreationNormalization

/-- The actual first guard enforces exactly eight serialized account entries. -/
theorem create_count {buffer input : Ptr} {s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen)
    (run : createVaultAt buffer input s = .ok () t) : specs.length = 8 := by
  unfold createVaultAt at run
  obtain ⟨value, first, countRun, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨valueEq, stateEq⟩ := (rawLoadU64_ok_iff ..).mp countRun
  subst first
  subst value
  obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨count, _⟩ := (require_ok_iff ..).mp checked
  have eq : s.readU64 input = 8 := by simpa only [beq_iff_eq] using count
  rw [layout.numAccsEq] at eq
  have converted := congrArg UInt64.toNat eq
  change specs.length % 2 ^ 64 = 8 at converted
  simpa only [Nat.mod_eq_of_lt layout.lenLt64] using converted

private theorem create_wrapper (s : SvmState) (input : Ptr) :
    createVault input s = createVaultAt (Withdrawal.workspacePointer s) input
      (Withdrawal.workspaceState s) := rfl

/-- Every successful serialized creation constructs its own eight-slot,
all-nonduplicate bundle. Arbitrary caller metas are permitted as inputs; account
count and absence of duplicate entries are conclusions of execution. -/
theorem successful_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : createVault ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    metas.length = 8 ∧ ∃ b : TxSlotBundle c metas signers ix program 8, ∀ i, b.nonDup i = true := by
  rw [create_wrapper] at run
  have layout := Withdrawal.workspace_layout (bounds.valid_input program)
  have count := create_count layout run
  rw [txAccSpecs_length] at count
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, parsed, _⟩ := Create.create_stages run
  obtain ⟨_, enough, _, _, _, _, _, _, _, _, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ :=
    layout.parseStrict8_ok parsed
  refine ⟨count, ⟨bounds, by omega, fun _ => true, ?_⟩, fun _ => rfl⟩
  intro i _
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact nd0
  | 1, _ => exact nd1
  | 2, _ => exact nd2
  | 3, _ => exact nd3
  | 4, _ => exact nd4
  | 5, _ => exact nd5
  | 6, _ => exact nd6
  | 7, _ => exact nd7

/-- Successful creation preserves any existing account different from the first
meta, with no count, uniqueness, writable-meta or policy assumptions. -/
theorem successful_other_unchanged {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : c.accts tracked = some old)
    (different : ∀ first ∈ metas.head?, tracked ≠ first.key)
    (run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post)
    (create : createVault ACC_MEM_LO (serializeTx c metas signers ix program) = .ok () post) :
    (commitTx c metas signers post).accts tracked = some old := by
  obtain ⟨_, b, nondup⟩ := successful_bundle bounds create
  apply OtherCreationFrame.successful_other_account_unchanged b nondup present ?_ run
  apply different (b.accMeta ⟨0, by decide⟩)
  cases metas with
  | nil => have := b.hLen; simp at this
  | cons first rest => rfl

/-- With any account list other than three entries, every public outcome
preserves an existing non-target account. Successful creation derives its own
strict eight-account geometry; all malformed/duplicate/rejected paths roll back. -/
theorem public_nonwithdrawal_unchanged {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix)
    (notThree : metas.length ≠ 3)
    (present : c.accts tracked = some old)
    (different : ∀ first ∈ metas.head?, tracked ≠ first.key) :
    (executeChainTxn c program entrypoint metas signers ix).accts tracked = some old := by
  change (match entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
    | .ok () post => commitTx c metas signers post | .err _ _ => c).accts tracked = some old
  cases run : entrypoint ACC_MEM_LO (serializeTx c metas signers ix program) with
  | err code post => exact present
  | ok result post =>
    cases result
    obtain ⟨_, cases⟩ := (Dispatch.success_iff (bounds.valid_input program)).mp run
    rcases cases with ⟨_, create⟩ | ⟨_, withdrawal⟩
    · exact successful_other_unchanged bounds present different run create
    · have count := (Withdrawal.successful (bounds.valid_input program)
        (by change 448 < STACK_MEM_HI.toNat; decide)
        (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
        (by change STACK_MEM_HI.toNat % 8 = 0; decide) withdrawal).1
      rw [txAccSpecs_length] at count
      exact False.elim (notThree count)

end VaultV1.Proofs.CreationNormalization
