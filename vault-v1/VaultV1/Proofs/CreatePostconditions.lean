import VaultV1.Proofs.CreateSuccess

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The actual created account's immutable fields and unchanged balance. -/
structure InitializedAccount (before after : SvmState)
    (vault recipient keyA keyB keyC : AccountView) (pid : Ptr) : Prop where
  owner : readPubkey after (AccountView.ownerPtr vault) = readPubkey before pid
  length : after.readU64 (vault + ABI.accDataLenOffset) = stateSize
  discriminator : after.readU64 (AccountView.dataPtr vault) = magic
  keyA : readPubkey after (AccountView.dataPtr vault + keyAOff) = readPubkey before (AccountView.keyPtr keyA)
  keyB : readPubkey after (AccountView.dataPtr vault + keyBOff) = readPubkey before (AccountView.keyPtr keyB)
  keyC : readPubkey after (AccountView.dataPtr vault + keyCOff) = readPubkey before (AccountView.keyPtr keyC)
  recipient : readPubkey after (AccountView.dataPtr vault + ownerOff) = readPubkey before (AccountView.keyPtr recipient)
  balance : after.readU64 (vault + ABI.accLamportsOffset) = before.readU64 (vault + ABI.accLamportsOffset)
  executable : after.readU8 (vault + ABI.accIsExecutableOffset) = before.readU8 (vault + ABI.accIsExecutableOffset)

/-- Successful actual initialization establishes fixed account fields against
original input. Native invocation and final-write frames supply preservation. -/
theorem initialize_account_properties {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {pid : Ptr}
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (sources : ∀ p, p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨ p = AccountView.keyPtr keyC →
      SourceGeometry buf vault p)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system pid s = .ok () t) :
    InitializedAccount s t vault recipient keyA keyB keyC pid := by
  have geometry := g.init
  obtain ⟨_, _, assigned, _, _, _, _, _, _, assignedOwner, assignedSize, final⟩ :=
    (initialize_ok_iff ..).mp run
  have dataBound := geometry.dataBound
  have vaultBound := g.vaultBound
  have vaultAbove := g.vaultAbove
  have below := g.scratchBelow
  have n3 := g.vaultOffset 3 (by decide)
  have n40 := g.vaultOffset 40 (by decide)
  have n72 := g.vaultOffset 72 (by decide)
  have n80 := g.vaultOffset 80 (by decide)
  have n88 := g.vaultOffset 88 (by decide)
  simp only [UInt64.reduceToNat] at n3 n40 n72 n80 n88
  have pidAssigned : readPubkey assigned pid = readPubkey s pid := by
    have finalPid : readPubkey t pid = readPubkey s pid := by
      apply readPubkey_eq_of_memEqRange g.programBound
      intro x inside
      have source := g.source_after g.programBound g.programAfterVault
      exact initialize_frame native geometry run x (not_inSpan_of_spansDisjoint source.scratch inside)
        (not_inSpan_of_spansDisjoint source.owner inside) (not_inSpan_of_spansDisjoint source.length inside)
        (not_inSpan_of_spansDisjoint source.data inside)
    have afterPid : readPubkey t pid = readPubkey assigned pid := by
      rw [final]
      apply readPubkey_eq_of_memEqRange g.programBound
      intro x inside
      exact initialized_frame assigned vault recipient keyA keyB keyC (buf + 88) x dataBound
        (not_inSpan_of_spansDisjoint (g.source_after g.programBound g.programAfterVault).data inside)
    exact afterPid.symm.trans finalPid
  have finalOwner : readPubkey t (AccountView.ownerPtr vault) = readPubkey assigned (AccountView.ownerPtr vault) := by
    rw [final]
    apply readPubkey_eq_of_memEqRange geometry.ownerBound
    intro x inside
    change (vault + 40).toNat ≤ x.toNat ∧ x.toNat < (vault + 40).toNat + 32 at inside
    rw [n40] at inside
    exact initialized_frame assigned vault recipient keyA keyB keyC (buf + 88) x dataBound
      (by change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144); rw [n88]; omega)
  have finalSize : t.readU64 (vault + ABI.accDataLenOffset) = assigned.readU64 (vault + ABI.accDataLenOffset) := by
    rw [final]
    apply readU64_eq_of_memEqRange (by change (vault + 80).toNat + 8 ≤ 2 ^ 64; rw [n80]; omega)
    intro x inside
    change (vault + 80).toNat ≤ x.toNat ∧ x.toNat < (vault + 80).toNat + 8 at inside
    rw [n80] at inside
    exact initialized_frame assigned vault recipient keyA keyB keyC (buf + 88) x dataBound
      (by change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144); rw [n88]; omega)
  have allSources (p : Ptr) (member : p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨
      p = AccountView.keyPtr keyC ∨ p = AccountView.keyPtr recipient) : SourceGeometry buf vault p := by
    rcases member with h | h | h | rfl
    · exact sources p (Or.inl h)
    · exact sources p (Or.inr (Or.inl h))
    · exact sources p (Or.inr (Or.inr h))
    · exact g.source_after g.recipientBound g.recipientAfterVault
  obtain ⟨a, b, c, r⟩ := initialize_original_keys native geometry allSources run
  refine ⟨finalOwner.trans (assignedOwner.trans pidAssigned), finalSize.trans assignedSize,
    initialize_magic run, a, b, c, r, ?_, ?_⟩
  · apply initialize_preserves_balance native geometry
      (p := vault + ABI.accLamportsOffset) (by change (vault + 72).toNat + 8 ≤ 2 ^ 64; rw [n72]; omega)
      ?_ ?_ ?_ ?_ run
    all_goals simp only [spansDisjoint, AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset,
      ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, n40, n72, n80, n88, UInt64.reduceToNat]; omega
  · change t.mem (vault + 3) = s.mem (vault + 3)
    apply initialize_frame native geometry run
    all_goals simp only [inSpan, AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset,
      ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, n3, n40, n80, n88, UInt64.reduceToNat]; omega

/-- Complete creation establishes these account fields relative to its original
serialized accounts; rent/Squads scratch is included in the proof. -/
theorem create_account_properties {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {multisigBump custodyBump vaultBump : UInt8}
    {originalSigner : Bool} {specs : List SerializedAccSpec}
    (h : CreationInputs buffer input s vault recipient multisig keyA keyB keyC system instructions
      ix pid multisigBump custodyBump vaultBump originalSigner specs)
    (sources : ∀ p, p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨ p = AccountView.keyPtr keyC →
      SourceGeometry (buffer + initWorkspaceOff) vault p)
    (run : createVaultAt buffer input s = .ok () t) :
    InitializedAccount s t vault recipient keyA keyB keyC pid := by
  obtain ⟨ready, prefixRun, metadata, frame⟩ := create_prefix_from_serialized buffer input s
    vault recipient multisig keyA keyB keyC system instructions ix pid multisigBump custodyBump
    specs h.layout h.count h.markers h.slots h.preflight h.workspace h.nonzero h.aligned h.accounts
    h.ixAbove h.ixBound h.supported h.funded h.configuration h.squadsGeometry h.recipientMarker
    h.multisigPda h.storedBump h.custodyPda
  have accountFrame (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat) : ready.mem x = s.mem x := by
    apply frame
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 184)
    have bound := h.workspace
    omega
  have readyInputs := h.initializer.frame metadata accountFrame
  rw [prefixRun] at run
  have facts := initialize_account_properties readyInputs.geometry readyInputs.native sources run
  have g := h.initializer.geometry
  have aboveKey (a : AccountView) (mem : a = keyA ∨ a = keyB ∨ a = keyC) :
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr a).toNat := by
    have bounds := h.accounts a (by rcases mem with e | e | e; exact Or.inr (Or.inr (Or.inr (Or.inl e))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
    have off : (AccountView.keyPtr a).toNat = a.toNat + 8 :=
      u64_add_toNat_noWrap (by change a.toNat + 8 < 2 ^ 64; omega)
    rw [off]; omega
  have aSame := account_key_frame (aboveKey keyA (Or.inl rfl)) (sources _ (Or.inl rfl)).bound accountFrame
  have bSame := account_key_frame (aboveKey keyB (Or.inr (Or.inl rfl))) (sources _ (Or.inr (Or.inl rfl))).bound accountFrame
  have cSame := account_key_frame (aboveKey keyC (Or.inr (Or.inr rfl))) (sources _ (Or.inr (Or.inr rfl))).bound accountFrame
  have rSame := account_key_frame g.recipientAbove g.recipientBound accountFrame
  have pSame := account_key_frame g.programAbove g.programBound accountFrame
  have n72 := g.vaultOffset 72 (by decide)
  have n3 := g.vaultOffset 3 (by decide)
  simp only [UInt64.reduceToNat] at n72 n3
  have bound := g.vaultBound
  have above := g.vaultAbove
  have balanceSame : ready.readU64 (vault + ABI.accLamportsOffset) = s.readU64 (vault + ABI.accLamportsOffset) :=
    account_word_frame (by change ACC_MEM_LO.toNat ≤ (vault + 72).toNat; rw [n72]; omega)
      (by change (vault + 72).toNat + 8 ≤ 2 ^ 64; rw [n72]; omega) accountFrame
  have executableSame : ready.readU8 (vault + ABI.accIsExecutableOffset) = s.readU8 (vault + ABI.accIsExecutableOffset) :=
    accountFrame _ (by change ACC_MEM_LO.toNat ≤ (vault + 3).toNat; rw [n3]; omega)
  exact ⟨facts.owner.trans pSame, facts.length, facts.discriminator, facts.keyA.trans aSame,
    facts.keyB.trans bSame, facts.keyC.trans cSame, facts.recipient.trans rSame,
    facts.balance.trans balanceSame, facts.executable.trans executableSame⟩

end VaultV1.Proofs.Create
