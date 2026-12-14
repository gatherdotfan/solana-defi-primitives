import VaultV1.Proofs.CreatePostconditions
import VaultV1.Proofs.CreateSerializedGeometry
import LeanSVM.Verify.TxCommitFrame

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.TxCommitFrame
namespace VaultV1.Proofs.Create

/-- Persistent fields established by a committed creation. -/
structure CreatedVault (c : Chain) (program vault recipient keyA keyB keyC : Pubkey)
    (balance : UInt64) (executable : Bool) : Prop where
  lookup : c.accts vault = some (c.acctOrEmpty vault)
  owner : (c.acctOrEmpty vault).owner = program
  length : (c.acctOrEmpty vault).data.size = 144
  discriminator : byteArrayReadU64 (c.acctOrEmpty vault).data 0 = magic
  keyA : byteArrayReadPubkey (c.acctOrEmpty vault).data 8 = keyA
  keyB : byteArrayReadPubkey (c.acctOrEmpty vault).data 40 = keyB
  keyC : byteArrayReadPubkey (c.acctOrEmpty vault).data 72 = keyC
  recipient : byteArrayReadPubkey (c.acctOrEmpty vault).data 104 = recipient
  lamports : (c.acctOrEmpty vault).lamports = balance
  executable : (c.acctOrEmpty vault).executable = executable

/-- Exact persistent readback of the newly allocated 144-byte account. This
serializer lemma accepts memory-field facts; the public creation theorem below
derives those facts from the actual handler. -/
theorem created_commit_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {post : SvmState}
    (b : TxSlotBundle c metas signers ix program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (writable : metaIsWritable metas (b.key ⟨0, by decide⟩) = true)
    (facts : InitializedAccount b.sPre post (b.slotPtr 0) (b.slotPtr 1)
      (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) b.progIdPtr) :
    CreatedVault (commitTx c metas signers post) program (b.key ⟨0, by decide⟩)
      (b.key ⟨1, by decide⟩) (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (b.acct ⟨0, by decide⟩).lamports (b.acct ⟨0, by decide⟩).executable := by
  have nv := nondup ⟨0, by decide⟩
  have commit := commitTx_writable_at_slot c metas signers post writable
    (by have := b.hLen; omega) rfl (b.hNonDup ⟨0, by decide⟩ nv)
  have acct : (commitTx c metas signers post).acctOrEmpty (b.key ⟨0, by decide⟩) =
      readChainAcctFromSlot post (b.key ⟨0, by decide⟩) (b.slotPtr 0) (b.acct ⟨0, by decide⟩).executable := by
    unfold Chain.acctOrEmpty
    rw [commit]
    rfl
  have dataEq : ((commitTx c metas signers post).acctOrEmpty (b.key ⟨0, by decide⟩)).data =
      readByteArray post (b.dataPtr 0) 144 := by
    rw [acct]
    change readByteArray post (b.dataPtr 0) (post.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = _
    rw [facts.length]
    rfl
  have bounds := serialized_slot_bounds b nondup ⟨0, by decide⟩
  dsimp only at bounds
  have dataNat : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have dataBound : (b.dataPtr 0).toNat + 144 < 2 ^ 64 := by rw [dataNat]; omega
  refine ⟨commit.trans (congrArg some acct.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [acct]
    exact facts.owner.trans b.lift_progId
  · rw [dataEq, readByteArray_size]
  · rw [dataEq, byteArrayReadU64_readByteArray _ _ _ _ (by decide) (by omega)]
    simpa only [UInt64.reduceOfNat, UInt64.add_zero, TxSlotBundle.dataPtr] using facts.discriminator
  · rw [dataEq, byteArrayReadPubkey_readByteArray _ _ _ _ (by decide) dataBound]
    have second := b.lift_read_keyPtr (nondup ⟨3, by decide⟩)
    dsimp only at second
    simpa only [UInt64.reduceOfNat, TxSlotBundle.dataPtr, keyAOff, keyBOff, keyCOff, ownerOff] using facts.keyA.trans second
  · rw [dataEq, byteArrayReadPubkey_readByteArray _ _ _ _ (by decide) dataBound]
    have second := b.lift_read_keyPtr (nondup ⟨4, by decide⟩)
    dsimp only at second
    simpa only [UInt64.reduceOfNat, TxSlotBundle.dataPtr, keyAOff, keyBOff, keyCOff, ownerOff] using facts.keyB.trans second
  · rw [dataEq, byteArrayReadPubkey_readByteArray _ _ _ _ (by decide) dataBound]
    have second := b.lift_read_keyPtr (nondup ⟨5, by decide⟩)
    dsimp only at second
    simpa only [UInt64.reduceOfNat, TxSlotBundle.dataPtr, keyAOff, keyBOff, keyCOff, ownerOff] using facts.keyC.trans second
  · rw [dataEq, byteArrayReadPubkey_readByteArray _ _ _ _ (by decide) dataBound]
    have second := b.lift_read_keyPtr (nondup ⟨1, by decide⟩)
    dsimp only at second
    simpa only [UInt64.reduceOfNat, TxSlotBundle.dataPtr, keyAOff, keyBOff, keyCOff, ownerOff] using facts.recipient.trans second
  · rw [acct]
    exact facts.balance.trans (b.slot_info nv).2.2.2.2.2.1
  · rw [acct]
    rfl


/-- Canonical serialized later slots are separated from all initializer writes.
This derives the three original-key source conditions from serialization. -/
theorem serialized_key_source {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {program : Pubkey} {buf : Ptr}
    (b : TxSlotBundle c metas signers ix program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (g : InitializerGeometry buf (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 6) b.progIdPtr)
    (i : Fin 8) (later : 0 < i.val) :
    SourceGeometry buf (b.slotPtr 0) (AccountView.keyPtr (b.slotPtr i.val)) := by
  have bounds := serialized_slot_bounds b nondup i
  have afterVault := serialized_later_slot b nondup i later
  have offset : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    u64_add_toNat_noWrap (by change (b.slotPtr i.val).toNat + 8 < 2 ^ 64; omega)
  apply g.source_after
  · rw [offset]; omega
  · rw [offset]; omega

private theorem workspace_original_layout {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (h : ValidSerializedInput (Withdrawal.workspaceState s) input specs ixLen) :
    ValidSerializedInput s input specs ixLen :=
  ⟨h.aboveAccLo, h.noWrap, h.lenLt64, h.numAccsEq, h.slotsValid, h.ixLenEq⟩

private theorem initialized_workspace_before {s t : SvmState}
    {vault recipient a b c pid : Ptr}
    (facts : InitializedAccount (Withdrawal.workspaceState s) t vault recipient a b c pid) :
    InitializedAccount s t vault recipient a b c pid :=
  ⟨facts.owner, facts.length, facts.discriminator, facts.keyA, facts.keyB, facts.keyC,
    facts.recipient, facts.balance, facts.executable⟩

private theorem public_account_properties {s t : SvmState} {input : Ptr}
    {vault recipient multisig a b c system instructions pid : Ptr}
    {ix : LeanSVM.ByteSlice} {specs : List SerializedAccSpec}
    {mb cb vb : UInt8} {signer : Bool}
    (h : CreationInputs (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s)
      vault recipient multisig a b c system instructions ix pid mb cb vb signer specs)
    (sources : ∀ p, p = AccountView.keyPtr a ∨ p = AccountView.keyPtr b ∨ p = AccountView.keyPtr c →
      SourceGeometry (Withdrawal.workspacePointer s + initWorkspaceOff) vault p)
    (run : entrypoint input s = .ok () t) :
    InitializedAccount s t vault recipient a b c pid := by
  have layout := workspace_original_layout h.layout
  have opcode : s.readU8 (afterAccsPtr input specs + 8) = 0 := by
    have tag := h.preflight.tag
    rw [h.slots.2.2.2.2.2.2.2.2.1] at tag
    exact tag
  rw [Dispatch.creation layout opcode] at run
  change createVaultAt (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s) = .ok () t at run
  exact initialized_workspace_before (create_account_properties h sources run)

/-- An actual public creation run establishes the persistent owner, immutable
fields, and exact original balance. All initialized-memory facts are derived
from the real handler, and original identities come from canonical serialization. -/
theorem public_created_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {instruction : ByteArray} {program : Pubkey} {post : SvmState}
    {multisigBump custodyBump vaultBump : UInt8} {originalSigner : Bool}
    (b : TxSlotBundle c metas signers instruction program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (writable : metaIsWritable metas (b.key ⟨0, by decide⟩) = true)
    (h : CreationInputs (Withdrawal.workspacePointer b.sPre) ACC_MEM_LO
      (Withdrawal.workspaceState b.sPre) (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
      (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) (b.slotPtr 7)
      ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, 2⟩ b.progIdPtr
      multisigBump custodyBump vaultBump originalSigner b.specs)
    (run : entrypoint ACC_MEM_LO b.sPre = .ok () post) :
    CreatedVault (executeChainTxn c program entrypoint metas signers instruction)
      program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (b.acct ⟨0, by decide⟩).lamports (b.acct ⟨0, by decide⟩).executable := by
  have sources : ∀ p, p = AccountView.keyPtr (b.slotPtr 3) ∨
      p = AccountView.keyPtr (b.slotPtr 4) ∨ p = AccountView.keyPtr (b.slotPtr 5) →
      SourceGeometry (Withdrawal.workspacePointer b.sPre + initWorkspaceOff) (b.slotPtr 0) p := by
    intro p member
    rcases member with rfl | rfl | rfl
    · exact serialized_key_source b nondup h.initializer.geometry ⟨3, by decide⟩ (by decide)
    · exact serialized_key_source b nondup h.initializer.geometry ⟨4, by decide⟩ (by decide)
    · exact serialized_key_source b nondup h.initializer.geometry ⟨5, by decide⟩ (by decide)
  have facts := public_account_properties h sources run
  change CreatedVault (match entrypoint ACC_MEM_LO b.sPre with
      | .ok () post => commitTx c metas signers post | .err _ _ => c) _ _ _ _ _ _ _ _
  rw [run]
  exact created_commit_readback b nondup writable facts

/-- Constructive persistent creation from original serialized conditions. Neither
handler success nor initialized post-state facts appear among the premises. -/
theorem public_creation_commit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {instruction : ByteArray} {program : Pubkey}
    {multisigBump custodyBump vaultBump : UInt8} {originalSigner : Bool}
    (b : TxSlotBundle c metas signers instruction program 8)
    (nondup : ∀ i, b.nonDup i = true)
    (writable : metaIsWritable metas (b.key ⟨0, by decide⟩) = true)
    (h : CreationInputs (Withdrawal.workspacePointer b.sPre) ACC_MEM_LO
      (Withdrawal.workspaceState b.sPre) (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
      (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) (b.slotPtr 7)
      ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, 2⟩ b.progIdPtr
      multisigBump custodyBump vaultBump originalSigner b.specs) :
    (∃ post, entrypoint ACC_MEM_LO b.sPre = .ok () post) ∧
    CreatedVault (executeChainTxn c program entrypoint metas signers instruction)
      program (b.key ⟨0, by decide⟩) (b.key ⟨1, by decide⟩)
      (b.key ⟨3, by decide⟩) (b.key ⟨4, by decide⟩) (b.key ⟨5, by decide⟩)
      (b.acct ⟨0, by decide⟩).lamports (b.acct ⟨0, by decide⟩).executable := by
  have layout : ValidSerializedInput b.sPre ACC_MEM_LO b.specs 2 :=
    workspace_original_layout h.layout
  obtain ⟨post, run⟩ := public_create_from_serialized ACC_MEM_LO b.sPre
    (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
    (b.slotPtr 6) (b.slotPtr 7) ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, 2⟩ b.progIdPtr
    multisigBump custodyBump vaultBump originalSigner b.specs layout h
  exact ⟨⟨post, run⟩, public_created_readback b nondup writable h run⟩

end VaultV1.Proofs.Create
