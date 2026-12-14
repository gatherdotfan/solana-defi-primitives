import VaultV1.Proofs.OtherCreationMemory
import VaultV1.Proofs.Withdrawal
import VaultV1.Proofs.Dispatch

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.OtherCreationFrame

/-! Native creation effects on a different existing account. The tracked
account may be writable and may occupy any non-target serialized position.
Failure rolls back. These leaves do not assume the external ownership rule for
same-program invocations, and do not claim inbound-CPI trace coverage. -/

/-- With at least eight serialized accounts, public success must be creation;
the actual withdrawal account-count check rules out the other opcode. -/
theorem public_success_is_creation {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 8)
    (run : entrypoint ACC_MEM_LO b.sPre = .ok () post) :
    createVault ACC_MEM_LO b.sPre = .ok () post := by
  obtain ⟨_, cases⟩ := (Dispatch.success_iff b.validInput).mp run
  rcases cases with ⟨_, create⟩ | ⟨_, withdrawal⟩
  · exact create
  · have count := (Withdrawal.successful b.validInput
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) withdrawal).1
    rw [TxSlotBundle.specs, txAccSpecs_length] at count
    have atLeast := b.hLen
    omega

private theorem workspace_handler (s : SvmState) :
    (Withdrawal.workspaceState s).cpiHandler = s.cpiHandler := rfl
private theorem workspace_memory (s : SvmState) (x : Ptr) :
    (Withdrawal.workspaceState s).mem x = s.mem x := rfl
private theorem create_wrapper (s : SvmState) (input : Ptr) :
    createVault input s = createVaultAt (Withdrawal.workspacePointer s) input
      (Withdrawal.workspaceState s) := rfl

/-- The actual public creation writes account memory only inside its first
Vault's owner, length, and 144-byte initialized data. -/
theorem public_creation_frame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (run : entrypoint ACC_MEM_LO b.sPre = .ok () post)
    (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat)
    (outsideOwner : ¬ inSpan (AccountView.ownerPtr (b.slotPtr 0)) 32 x)
    (outsideLength : ¬ inSpan (b.slotPtr 0 + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr (b.slotPtr 0)) 144 x) : post.mem x = b.sPre.mem x := by
  let s := Withdrawal.workspaceState b.sPre
  let buffer := Withdrawal.workspacePointer b.sPre
  have originalRun := public_success_is_creation b run
  rw [create_wrapper] at originalRun
  have runAt : createVaultAt buffer ACC_MEM_LO s = .ok () post := originalRun
  obtain ⟨v, r, m, a, bb, cc, sy, ins, instruction, pid, _, _, _, parsed, _⟩ := Create.create_stages runAt
  obtain ⟨_, _, ve, re, me, ae, be, ce, se, ie, ixe, pe, _⟩ :=
    (Withdrawal.workspace_layout b.validInput).parseStrict8_ok parsed
  rw [ve, re, me, ae, be, ce, se, ie, ixe, pe] at parsed
  have g := Create.serialized_initializer_geometry b nondup
  have native : s.cpiHandler = defaultCpiHandler :=
    (workspace_handler b.sPre).trans (Create.serialized_runtime b).1
  rw [← workspace_memory b.sPre x]
  apply OtherCreationMemory.create_frame parsed
    (by change (STACK_MEM_HI - 448).toNat + 448 < 2 ^ 64; decide)
    (by change STACK_MEM_HI - 448 ≠ 0; decide)
    (by change (STACK_MEM_HI - 448).toNat < ACC_MEM_LO.toNat; decide)
    (by change (STACK_MEM_HI - 448).toNat % 8 = 0; decide)
    native g.init runAt x
    ?_ outsideOwner outsideLength outsideData
  change ¬ ((STACK_MEM_HI - 448).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 448).toNat + 448)
  have low : (STACK_MEM_HI - 448).toNat + 448 < ACC_MEM_LO.toNat := by decide
  omega

/-- Complete persistent equality for every already-existing non-target account,
even if writable. The raw commit frame includes its owner, balance, length and
all original data, and commit preserves its executable flag. -/
theorem successful_other_account_unchanged {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (present : c.accts tracked = some old)
    (different : tracked ≠ b.key ⟨0, by decide⟩)
    (run : entrypoint ACC_MEM_LO b.sPre = .ok () post) :
    (commitTx c metas signers post).accts tracked = some old := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix program post tracked old b.hB present
  intro j hj key nondupJ
  dsimp only
  let p := b.slotPtr j
  have oldEq : c.acctOrEmpty (metas[j]'hj).key = old := by
    unfold Chain.acctOrEmpty
    rw [key, present]
  have info := serializeTx_slot_info c metas signers ix program b.hB hj nondupJ
  have oldBound := info.2.1
  rw [oldEq] at oldBound
  change p.toNat + 88 + old.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at oldBound
  have jNe : 0 ≠ j := by
    intro eq
    subst j
    apply different
    exact key.symm
  have separate := serializeTx_nonDup_disj_slots c metas signers ix program b.hB
    (i := 0) (j := j) (by have := b.hLen; omega) hj jNe
    (b.hNonDup ⟨0, by decide⟩ (nondup ⟨0, by decide⟩)) nondupJ
  rw [oldEq] at separate
  have target := Create.serialized_slot_bounds b nondup ⟨0, by decide⟩
  dsimp only at target
  have n40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by change p.toNat + 40 < 2 ^ 64; exact by omega)
  have target40 : (b.slotPtr 0 + 40).toNat = (b.slotPtr 0).toNat + 40 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 0).toNat + 40 < 2 ^ 64; omega)
  have target80 : (b.slotPtr 0 + 80).toNat = (b.slotPtr 0).toNat + 80 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 0).toNat + 80 < 2 ^ 64; omega)
  have target88 : (b.slotPtr 0 + 88).toNat = (b.slotPtr 0).toNat + 88 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 0).toNat + 88 < 2 ^ 64; omega)
  change (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size + 10240 ≤ p.toNat ∨
    p.toNat + 88 + old.data.size + 10240 ≤ (b.slotPtr 0).toNat at separate
  have pAbove : ACC_MEM_LO.toNat ≤ p.toNat := info.1
  intro x inside
  change (p + 40).toNat ≤ x.toNat ∧ x.toNat < (p + 40).toNat + (48 + old.data.size) at inside
  rw [n40] at inside
  apply public_creation_frame b nondup run x (by omega)
  all_goals simp only [inSpan, AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset,
    ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, target40, target80, target88, UInt64.reduceToNat]; omega

/-- All public outcomes preserve the complete existing non-target account.
Malformed instructions and rejected creation paths use actual transaction rollback. -/
theorem all_outcomes_other_account_unchanged {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program tracked : Pubkey} {old : ChainAcct}
    (b : TxSlotBundle c metas signers ix program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (present : c.accts tracked = some old)
    (different : tracked ≠ b.key ⟨0, by decide⟩) :
    (executeChainTxn c program entrypoint metas signers ix).accts tracked = some old := by
  change (match entrypoint ACC_MEM_LO b.sPre with
    | .ok () post => commitTx c metas signers post | .err _ _ => c).accts tracked = some old
  cases run : entrypoint ACC_MEM_LO b.sPre with
  | err code post => exact present
  | ok result post =>
    cases result
    exact successful_other_account_unchanged b nondup present different run

end VaultV1.Proofs.OtherCreationFrame
