import VaultV1.Proofs.CreateEffects
import VaultV1.Proofs.Rent
import VaultV1.Proofs.SquadsAddresses
import VaultV1.Proofs.TransactionSigners

open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify
namespace VaultV1.Proofs.Create

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩
    cases u
    exact h
  · intro h
    exact ⟨(), h⟩

private theorem executable_run (account : AccountView) (s : SvmState) :
    AccountView.isExecutable account s =
      .ok (s.readU8 (account + ABI.accIsExecutableOffset) != 0) s := rfl

/-- The actual buffer-taking creation path decomposes into its read-only
preflight, rent syscall, current Squads validator, and authoritative initializer.
No successful phase is assumed: each equation follows from the whole run. -/
theorem create_stages {buffer input : Ptr} {s t : SvmState}
    (run : createVaultAt buffer input s = .ok () t) :
    ∃ vault recipient multisig keyA keyB keyC system instructions ix programId reserve rented ready,
      Input.parseStrict8 input Err.invalidAccountData s =
        .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s ∧
      vaultReserveAt buffer s = .ok reserve rented ∧
      reserve ≤ rented.readU64 (vault + ABI.accLamportsOffset) ∧
      0 < rented.readU64 (vault + ABI.accLamportsOffset) ∧
      VaultV1.Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff)
        multisig recipient (AccountView.keyPtr keyA) (AccountView.keyPtr keyB)
        (AccountView.keyPtr keyC) (rented.readU8 (ix.ptr + 1)) rented = .ok () ready ∧
      initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system
        programId ready = .ok () t := by
  unfold createVaultAt at run
  obtain ⟨count, s1, countRun, tail1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp countRun
  obtain ⟨_, s2, checkCount, tail2⟩ := (bind_ok_iff ..).mp tail1
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp checkCount
  obtain ⟨⟨vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId⟩,
    s3, parsed, tail3⟩ := (bind_ok_iff ..).mp tail2
  obtain ⟨rfl, _⟩ := Input.parseStrict8_sound input Err.invalidAccountData s2 s3
    vault recipient multisig keyA keyB keyC system instructions ix programId parsed
  simp [-bind_pure_comp, bind_ok_iff, unit_exists, require_ok_iff, loadU8_ok_iff,
    requireWritable_ok_iff, requireSigner_ok_iff, requireKeyNe_ok_iff,
    and_assoc] at tail3
  obtain ⟨_, _, _, _, _, _, _, _, _, signatureState, signatureRun, signatureTail⟩ := tail3
  have signatureRun' : requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId s3 = .ok () signatureState := signatureRun
  have same := (requireThreeTransactionSigners_exact signatureRun').1
  subst signatureState
  obtain ⟨checkedState, checked, rest⟩ := signatureTail
  obtain ⟨rfl, z0, z1, z2, z3⟩ := checkSystemProg_sound system s3 checkedState (by simpa only [requireSystemProgram_eq] using checked)
  simp [-bind_pure_comp, requireKeyEq_ok_iff,
    executable_run, AccountView.dataLen, rawLoadU64_ok_iff,
    and_assoc] at rest
  obtain ⟨_, _, _, _, _, _, _, reserve, rented, rentRun, tail⟩ := rest
  simp [-bind_pure_comp, AccountView.lamports, rawLoadU64_ok_iff, and_assoc] at tail
  obtain ⟨funded, positive, ready, squadsRun, initRun⟩ := tail
  exact ⟨vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId,
    reserve, rented, ready, parsed, rentRun, funded, positive, squadsRun, initRun⟩

/-- The shared rent and Squads prefix preserves all memory outside its first
184 bytes and preserves the native CPI handler. Its equations are derived from
whole-handler success, not supplied as a successful-validation hypothesis. -/
theorem create_prefix {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset (s.writeBytes buffer s.rent.toBytes) multisig))
    (run : createVaultAt buffer input s = .ok () t) :
    ∃ ready,
      initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system
        programId ready = .ok () t ∧
      ready.cpiHandler = s.cpiHandler ∧
      (∀ x, ¬ inSpan buffer 184 x → ready.mem x = s.mem x) := by
  obtain ⟨v, r, m, a, b, c, sy, ins, ix', pid, reserve, rented, ready,
    parsed', rentRun, _, _, squadsRun, initRun⟩ := create_stages run
  rw [parsed] at parsed'
  cases parsed'
  have rentState := vaultReserveAt_state nonzero stack aligned rentRun
  have metaRent := vaultReserveAt_metadata nonzero stack aligned rentRun
  have metaSquads := SquadsAddresses.currentAt_metadata squadsRun
  have geometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset rented multisig) := by
    rw [rentState]
    exact squadsGeometry
  obtain ⟨_, _, _, _, _, _, frame⟩ := SquadsAddresses.currentAt_canonical geometry squadsRun
  refine ⟨ready, initRun, metaSquads.2.1.trans metaRent.2.1, ?_⟩
  intro x outside
  have n24 : (buffer + squadsWorkspaceOff).toNat = buffer.toNat + 24 :=
    u64_add_toNat_noWrap (by change buffer.toNat + 24 < 2 ^ 64; omega)
  have small : ¬ inSpan (buffer + squadsWorkspaceOff) 160 x := by
    unfold inSpan at *
    simp only [UInt64.reduceToNat] at *
    rw [n24]
    omega
  rw [frame x small, rentState]
  apply SvmState.writeBytes_mem_outside
  · rw [RentSysvar.toBytes_length]
    omega
  · rw [RentSysvar.toBytes_length]
    unfold inSpan at outside
    simp only [UInt64.reduceToNat] at outside
    omega

/-- Account keys survive the actual rent/Squads prefix by ordinary disjoint
runtime geometry, so the initialized fields bind to the original input keys. -/
theorem create_original_keys {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset (s.writeBytes buffer s.rent.toBytes) multisig))
    (native : s.cpiHandler = defaultCpiHandler)
    (initGeometry : InitGeometry (buffer + initWorkspaceOff) vault system)
    (sources : ∀ p, p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨
      p = AccountView.keyPtr keyC ∨ p = AccountView.keyPtr recipient →
        SourceGeometry (buffer + initWorkspaceOff) vault p ∧ spansDisjoint buffer 184 p 32)
    (run : createVaultAt buffer input s = .ok () t) :
    readPubkey t (AccountView.dataPtr vault + keyAOff) = readPubkey s (AccountView.keyPtr keyA) ∧
    readPubkey t (AccountView.dataPtr vault + keyBOff) = readPubkey s (AccountView.keyPtr keyB) ∧
    readPubkey t (AccountView.dataPtr vault + keyCOff) = readPubkey s (AccountView.keyPtr keyC) ∧
    readPubkey t (AccountView.dataPtr vault + ownerOff) = readPubkey s (AccountView.keyPtr recipient) := by
  obtain ⟨ready, initRun, handler, frame⟩ := create_prefix parsed bound nonzero stack aligned squadsGeometry run
  have keys := initialize_original_keys (handler.trans native) initGeometry
    (fun p member => (sources p member).1) initRun
  have original (p : Ptr) (member : p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨
      p = AccountView.keyPtr keyC ∨ p = AccountView.keyPtr recipient) :
      readPubkey ready p = readPubkey s p := by
    apply readPubkey_eq_of_memEqRange (sources p member).1.bound
    intro x inside
    exact frame x (not_inSpan_of_spansDisjoint (sources p member).2 inside)
  rw [original _ (Or.inl rfl), original _ (Or.inr (Or.inl rfl)),
    original _ (Or.inr (Or.inr (Or.inl rfl))),
    original _ (Or.inr (Or.inr (Or.inr rfl)))] at keys
  exact keys

/-- A byte outside the complete workspace is outside the initializer slice. -/
theorem workspace_outside_init {buffer x : Ptr} (bound : buffer.toNat + 448 < 2 ^ 64)
    (outside : ¬ inSpan buffer 448 x) : ¬ inSpan (buffer + initWorkspaceOff) 264 x := by
  have offset : (buffer + initWorkspaceOff).toNat = buffer.toNat + 184 :=
    u64_add_toNat_noWrap (by change buffer.toNat + 184 < 2 ^ 64; omega)
  unfold inSpan at *
  simp only [UInt64.reduceToNat] at *
  rw [offset]
  omega

theorem workspace_outside_prefix {buffer x : Ptr}
    (outside : ¬ inSpan buffer 448 x) : ¬ inSpan buffer 184 x := by
  unfold inSpan at *
  simp only [UInt64.reduceToNat] at *
  omega

/-- Whole creation canonically binds the vault address to the fixed namespace,
original recipient key, and original executing-program ID. PDA input bytes are
derived from the real stored descriptors, including prefix preservation. -/
theorem create_canonical_binding {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset (s.writeBytes buffer s.rent.toBytes) multisig))
    (keyNonzero : AccountView.keyPtr recipient ≠ 0)
    (sources : ∀ p, p = programId ∨ p = AccountView.keyPtr recipient ∨ p = AccountView.keyPtr vault →
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint buffer 448 p 32)
    (run : createVaultAt buffer input s = .ok () t) :
    ∃ bump, tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      (s.readBytes programId 32) = some (s.readBytes (AccountView.keyPtr vault) 32, bump) := by
  obtain ⟨ready, initRun, _, frame⟩ := create_prefix parsed bound nonzero stack aligned squadsGeometry run
  have offset : (buffer + initWorkspaceOff).toNat = buffer.toNat + 184 :=
    u64_add_toNat_noWrap (by change buffer.toNat + 184 < 2 ^ 64; omega)
  have initNonzero : buffer + initWorkspaceOff ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [offset] at natEq
    change buffer.toNat + 184 = 0 at natEq
    omega
  have initBound : (buffer + initWorkspaceOff).toNat + 264 < 2 ^ 64 := by rw [offset]; omega
  have initSources (p : Ptr)
      (member : p = programId ∨ p = AccountView.keyPtr recipient ∨ p = AccountView.keyPtr vault) :
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (buffer + initWorkspaceOff) 264 p 32 := by
    have src := sources p member
    refine ⟨src.1, ?_⟩
    unfold spansDisjoint at *
    simp only [UInt64.reduceToNat] at *
    rw [offset]
    omega
  obtain ⟨bump, canonical⟩ := initialize_canonical_binding initBound initNonzero keyNonzero
    (fun p member => initSources p (by rcases member with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)) initRun
  have original (p : Ptr)
      (member : p = programId ∨ p = AccountView.keyPtr recipient ∨ p = AccountView.keyPtr vault) :
      ready.readBytes p 32 = s.readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (sources p member).1
    intro x lo hi
    exact frame x (workspace_outside_prefix (not_inSpan_of_spansDisjoint (sources p member).2 ⟨lo, hi⟩))
  rw [original _ (Or.inr (Or.inl rfl)), original _ (Or.inl rfl),
    original _ (Or.inr (Or.inr rfl))] at canonical
  exact ⟨bump, canonical⟩

/-- Whole-handler byte frame, from entry through the real rent/Squads prefix
and native Allocate/Assign. Outside scratch, only vault owner, length and
144-byte immutable data are written; lamport fields are excluded. -/
theorem create_frame {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset (s.writeBytes buffer s.rent.toBytes) multisig))
    (native : s.cpiHandler = defaultCpiHandler)
    (initGeometry : InitGeometry (buffer + initWorkspaceOff) vault system)
    (run : createVaultAt buffer input s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan buffer 448 x)
    (outsideOwner : ¬ inSpan (AccountView.ownerPtr vault) 32 x)
    (outsideLength : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr vault) 144 x) :
    t.mem x = s.mem x := by
  obtain ⟨ready, initRun, handler, frame⟩ := create_prefix parsed bound nonzero stack aligned squadsGeometry run
  exact (initialize_frame (handler.trans native) initGeometry initRun x
    (workspace_outside_init bound outsideScratch) outsideOwner outsideLength outsideData).trans
      (frame x (workspace_outside_prefix outsideScratch))

/-- Creation preserves any bounded balance word disjoint from the explicitly
listed write regions; this applies to every serialized account's lamports. -/
theorem create_preserves_balance {buffer input p : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset (s.writeBytes buffer s.rent.toBytes) multisig))
    (native : s.cpiHandler = defaultCpiHandler)
    (initGeometry : InitGeometry (buffer + initWorkspaceOff) vault system)
    (wordBound : p.toNat + 8 ≤ 2 ^ 64)
    (scratch : spansDisjoint buffer 448 p 8)
    (owner : spansDisjoint (AccountView.ownerPtr vault) 32 p 8)
    (length : spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 p 8)
    (data : spansDisjoint (AccountView.dataPtr vault) 144 p 8)
    (run : createVaultAt buffer input s = .ok () t) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_memEqRange wordBound
  intro x inside
  exact create_frame parsed bound nonzero stack aligned squadsGeometry native initGeometry run x
    (not_inSpan_of_spansDisjoint scratch inside) (not_inSpan_of_spansDisjoint owner inside)
    (not_inSpan_of_spansDisjoint length inside) (not_inSpan_of_spansDisjoint data inside)

/-- The actual creation funding check applies to the original input balance
and the exact supported rent reserve; rent scratch cannot change that balance. -/
theorem create_initial_reserve {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig keyA keyB keyC system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {programId : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (wordBound : (vault + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (scratch : spansDisjoint buffer 24 (vault + ABI.accLamportsOffset) 8)
    (run : createVaultAt buffer input s = .ok () t) :
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (s.readU64 (vault + ABI.accLamportsOffset)).toNat ∧
    0 < s.readU64 (vault + ABI.accLamportsOffset) := by
  obtain ⟨v, r, m, a, b, c, sy, ins, ix', pid, reserve, rented, ready,
    parsed', rentRun, funded, positive, _, _⟩ := create_stages run
  rw [parsed] at parsed'
  cases parsed'
  obtain ⟨supported, exactReserve, frame⟩ := vaultReserveAt_exact nonzero stack aligned rentRun
  have same : rented.readU64 (vault + ABI.accLamportsOffset) =
      s.readU64 (vault + ABI.accLamportsOffset) := by
    apply readU64_eq_of_memEqRange wordBound
    intro x inside
    apply frame
    have outside := not_inSpan_of_spansDisjoint scratch inside
    unfold inSpan at outside
    simp only [UInt64.reduceToNat] at outside
    omega
  rw [same] at funded positive
  exact ⟨supported, exactReserve ▸ (UInt64.le_iff_toNat_le.mp funded), positive⟩

end VaultV1.Proofs.Create
