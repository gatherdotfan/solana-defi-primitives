import VaultV1.Proofs.CreatePostconditions

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The stored bump is exactly the canonical original-input PDA bump. Both
native CPIs preserve its scratch byte before final initialization copies it. -/
theorem initialize_canonical_bump {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {pid : Ptr}
    {bump : UInt8} {originalSigner : Bool}
    (h : InitializerInputs buf s vault recipient system pid bump originalSigner)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system pid s = .ok () t) :
    t.readU8 (AccountView.dataPtr vault + bumpOff) = bump := by
  have g := h.geometry
  have recipientNonzero : AccountView.keyPtr recipient ≠ 0 := by
    intro eq; have above := g.recipientAbove; rw [eq] at above
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) above
  have programNonzero : pid ≠ 0 := by
    intro eq; have above := g.programAbove; rw [eq] at above
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) above
  have canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      (s.readBytes pid 32) = some (s.readBytes (AccountView.keyPtr vault) 32, bump) := by
    rw [h.programIdentity]; exact h.canonical
  have pda := (initializer_pda_succeeds buf s recipient vault pid bump g.scratchBound g.nonzero g.aligned
    recipientNonzero programNonzero g.pda_sources canonical).1
  obtain ⟨pdaState, allocated, assigned, pdaRun, _, sysA, callA, sysB, callB, _, _, final⟩ :=
    (initialize_ok_iff ..).mp run
  rw [pda] at pdaRun
  cases pdaRun
  let signed := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  have allocateRun : allocateVault system vault (buf + 8) (buf + 96) signed = .ok () allocated :=
    (allocate_ok_iff ..).mpr ⟨sysA, callA⟩
  have assignRun := (assign_ok_iff ..).mpr ⟨sysB, callB⟩
  have signedHandler : signed.cpiHandler = defaultCpiHandler :=
    (signing_configuration buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump).1.trans h.native
  obtain ⟨_, _, _, _, _, _, _, _, handler⟩ := sysInvokeSignedC_preserves_caller_meta
    (buf + 96) (buf + 96 + 56) 1 (buf + 96 + 152) 1 _ allocated 0 callA
  have allocatedHandler : allocated.cpiHandler = defaultCpiHandler :=
    handler.trans ((allocation_handler signed system vault (buf + 8) (buf + 96)).trans signedHandler)
  have n88 := g.scratchOffset 88 (by decide)
  have n96 := g.scratchOffset 96 (by decide)
  have v40 := g.vaultOffset 40 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  simp only [UInt64.reduceToNat] at n88 n96 v40 v80 v88
  have below := g.scratchBelow
  have above := g.vaultAbove
  have sb := g.scratchBound
  have sy := g.systemAbove
  have adapterBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have sysSeparate : spansDisjoint (buf + 96) 168 (AccountView.keyPtr system) 32 :=
    Or.inl (by rw [n96]; change buf.toNat + 96 + 168 ≤ _; omega)
  have scratchOutside : ¬ inSpan (buf + 96) 168 (buf + 88) := by
    simp only [inSpan, n96, n88, UInt64.reduceToNat]; omega
  have ownerOutside : ¬ inSpan (AccountView.ownerPtr vault) 32 (buf + 88) := by
    simp only [inSpan, AccountView.ownerPtr, v40, n88, UInt64.reduceToNat]; omega
  have lengthOutside : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 (buf + 88) := by
    simp only [inSpan, ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, v80, n88, UInt64.reduceToNat]; omega
  have dataOutside : ¬ inSpan (AccountView.dataPtr vault) 144 (buf + 88) := by
    simp only [inSpan, AccountView.dataPtr, ABI.accDataOffset, v88, n88, UInt64.reduceToNat]; omega
  have afterAssign := assign_native_frame allocatedHandler adapterBound g.systemBound sysSeparate
    g.init.ownerBound assignRun (buf + 88) scratchOutside ownerOutside
  have afterAllocate := allocate_native_frame signedHandler adapterBound g.systemBound sysSeparate
    g.init.lengthBound (Nat.le_of_lt g.init.dataBound) allocateRun (buf + 88) scratchOutside lengthOutside dataOutside
  have digestLength := (tryFindPda_some_spec _ _ h.canonical).2.2.2.1
  have bumpValue := signing_bump buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump digestLength sb
  rw [final, initialized_bump _ _ _ _ _ _ _ g.init.dataBound dataOutside]
  exact afterAssign.trans (afterAllocate.trans bumpValue)

/-- The initialized format has exactly seven zero padding bytes. -/
theorem initialize_zero_padding {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {pid : Ptr}
    (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system pid s = .ok () t)
    (x : Ptr) (lo : (AccountView.dataPtr vault).toNat + 137 ≤ x.toNat)
    (hi : x.toNat < (AccountView.dataPtr vault).toNat + 144) : t.mem x = 0 := by
  obtain ⟨_, _, assigned, _, _, _, _, _, _, _, _, final⟩ := (initialize_ok_iff ..).mp run
  rw [final]
  exact initialized_padding assigned vault recipient keyA keyB keyC (buf + 88) x bound lo hi

/-- Complete creation stores the canonical original bump and zero padding. -/
theorem create_format_tail {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {multisigBump custodyBump vaultBump : UInt8}
    {originalSigner : Bool} {specs : List SerializedAccSpec}
    (h : CreationInputs buffer input s vault recipient multisig keyA keyB keyC system instructions
      ix pid multisigBump custodyBump vaultBump originalSigner specs)
    (run : createVaultAt buffer input s = .ok () t) :
    t.readU8 (AccountView.dataPtr vault + bumpOff) = vaultBump ∧
      ∀ x, (AccountView.dataPtr vault).toNat + 137 ≤ x.toNat →
        x.toNat < (AccountView.dataPtr vault).toNat + 144 → t.mem x = 0 := by
  obtain ⟨ready, prefixRun, metadata, frame⟩ := create_prefix_from_serialized buffer input s
    vault recipient multisig keyA keyB keyC system instructions ix pid multisigBump custodyBump
    specs h.layout h.count h.markers h.slots h.preflight h.workspace h.nonzero h.aligned h.accounts
    h.ixAbove h.ixBound h.supported h.funded h.configuration h.squadsGeometry h.recipientMarker
    h.multisigPda h.storedBump h.custodyPda
  have readyInputs := h.initializer.frame metadata (fun x above => frame x (by
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 184)
    have bound := h.workspace; omega))
  rw [prefixRun] at run
  exact ⟨initialize_canonical_bump readyInputs run,
    initialize_zero_padding readyInputs.geometry.init.dataBound run⟩

end VaultV1.Proofs.Create
