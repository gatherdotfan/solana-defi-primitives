import VaultV1.Proofs.CreateComposition

open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Original serialized byte conditions checked before creation writes scratch. -/
structure CreationPreflight (s : SvmState) (input : Ptr)
    (vault recipient keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (programId : Ptr) : Prop where
  count : s.readU64 input = 8
  ixLength : ix.len = 2
  tag : s.readU8 ix.ptr = 0
  writable : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0
  signerA : s.readU8 (keyA + ABI.accIsSignerOffset) ≠ 0
  signerB : s.readU8 (keyB + ABI.accIsSignerOffset) ≠ 0
  signerC : s.readU8 (keyC + ABI.accIsSignerOffset) ≠ 0
  distinctAB : readPubkey s (AccountView.keyPtr keyA) ≠ readPubkey s (AccountView.keyPtr keyB)
  distinctAC : readPubkey s (AccountView.keyPtr keyA) ≠ readPubkey s (AccountView.keyPtr keyC)
  distinctBC : readPubkey s (AccountView.keyPtr keyB) ≠ readPubkey s (AccountView.keyPtr keyC)
  transactionSigners : ValidCreationSignerBytes instructions (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId s
  systemKey : SystemKey s system
  systemExecutable : s.readU8 (system + ABI.accIsExecutableOffset) ≠ 0
  recipientOwner : readPubkey s (AccountView.ownerPtr recipient) = readPubkey s (AccountView.keyPtr system)
  recipientEmpty : s.readU64 (recipient + ABI.accDataLenOffset) = 0
  recipientNotExecutable : s.readU8 (recipient + ABI.accIsExecutableOffset) = 0
  vaultOwner : readPubkey s (AccountView.ownerPtr vault) = readPubkey s (AccountView.keyPtr system)
  vaultEmpty : s.readU64 (vault + ABI.accDataLenOffset) = 0
  vaultNotExecutable : s.readU8 (vault + ABI.accIsExecutableOffset) = 0

private theorem bind_run {α β} (m : SolanaM α) (f : α → SolanaM β)
    (s t : SvmState) (a : α) (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

/-- The actual read-only preflight reduces creation to its real rent/Squads/
initializer suffix. This equality holds regardless of the initializer outcome. -/
theorem create_preflight_reduce (buffer input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (programId : Ptr)
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (facts : CreationPreflight s input vault recipient keyA keyB keyC system instructions ix programId) :
    createVaultAt buffer input s =
      (do
        let reserve ← vaultReserveAt buffer
        let funding ← AccountView.lamports vault
        SolanaM.require (funding >= reserve && funding > 0) Err.insufficientFunds
        VaultV1.Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff) multisig recipient
          (AccountView.keyPtr keyA) (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (← loadU8 ix.ptr 1)
        initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId) s := by
  have writable : requireWritable vault Err.invalidAccountData s = .ok () s := (requireWritable_ok_iff ..).mpr ⟨facts.writable, rfl⟩
  have signerA : requireSigner keyA Err.missingRequiredSignature s = .ok () s := (requireSigner_ok_iff ..).mpr ⟨facts.signerA, rfl⟩
  have signerB : requireSigner keyB Err.missingRequiredSignature s = .ok () s := (requireSigner_ok_iff ..).mpr ⟨facts.signerB, rfl⟩
  have signerC : requireSigner keyC Err.missingRequiredSignature s = .ok () s := (requireSigner_ok_iff ..).mpr ⟨facts.signerC, rfl⟩
  have ab := (requireKeyNe_ok_iff _ _ Err.invalidAccountData s s).mpr ⟨facts.distinctAB, rfl⟩
  have ac := (requireKeyNe_ok_iff _ _ Err.invalidAccountData s s).mpr ⟨facts.distinctAC, rfl⟩
  have bc := (requireKeyNe_ok_iff _ _ Err.invalidAccountData s s).mpr ⟨facts.distinctBC, rfl⟩
  have tx := requireThreeTransactionSigners_succeeds instructions (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId s facts.transactionSigners
  have sys := (system_ok_iff system s s).mpr ⟨facts.systemKey, rfl⟩
  have recipientOwner := (requireKeyEq_ok_iff _ _ Err.illegalOwner s s).mpr ⟨facts.recipientOwner, rfl⟩
  have vaultOwner := (requireKeyEq_ok_iff _ _ Err.illegalOwner s s).mpr ⟨facts.vaultOwner, rfl⟩
  unfold createVaultAt
  simp only [Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, facts.count,
    SolanaM.require, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, parsed,
    facts.ixLength, loadU8, rawLoadU8, UInt64.add_zero, facts.tag,
    writable, signerA, signerB, signerC, ab, ac, bc, tx, requireSystemProgram_eq, sys,
    AccountView.isExecutable, bne_iff_ne, ite_eq_left facts.systemExecutable,
    recipientOwner, AccountView.dataLen, facts.recipientEmpty, facts.recipientNotExecutable,
    bne_self_eq_false, Bool.not_false, vaultOwner, facts.vaultEmpty, facts.vaultNotExecutable]

/-- Strict parsing is constructed from valid serialization and the original
nonduplicate marker bytes, without assuming a successful parser execution. -/
theorem creation_parse (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2) (count : specs.length = 8)
    (markers : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker) :
    Input.parseStrict8 input Err.invalidAccountData s = .ok
      (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2, accPtr input specs 3,
       accPtr input specs 4, accPtr input specs 5, accPtr input specs 6, accPtr input specs 7,
       { ptr := afterAccsPtr input specs + 8, len := 2 }, afterAccsPtr input specs + 8 + 2) s := by
  have parsed := layout.parse8_valid (by omega)
  have marker (i : Nat) (small : i < 8) :
      AccountView.requireNonDup (accPtr input specs i) Err.invalidAccountData s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨markers i small, rfl⟩
  unfold Input.parseStrict8
  simp only [Bind.bind, SolanaM.bind, parsed, marker 0 (by decide), marker 1 (by decide),
    marker 2 (by decide), marker 3 (by decide), marker 4 (by decide), marker 5 (by decide),
    marker 6 (by decide), marker 7 (by decide), Pure.pure, SolanaM.pure]

/-- All runtime state except byte-addressed memory is identical. -/
def SameRuntime (s t : SvmState) : Prop :=
  { s with mem := fun _ => 0 } = { t with mem := fun _ => 0 }

private theorem sameRuntime_bytes (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    SameRuntime s (s.writeBytes p bytes) := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 p b) (p + 1)

theorem sameRuntime_state {s t : SvmState} (same : SameRuntime s t) :
    t = { s with mem := t.mem } := by
  exact (congrArg (fun u : SvmState => { u with mem := t.mem }) same).symm

/-- The actual current Squads validator changes no runtime metadata; this
includes authenticated caller privileges, CPI baselines, and transaction budget. -/
theorem squads_runtime {s t : SvmState} {buf multisig custody keyA keyB keyC : Ptr} {index : UInt8}
    (run : VaultV1.Squads.validateCurrentSquadsAt buf multisig custody keyA keyB keyC index s = .ok () t) :
    SameRuntime s t := by
  obtain ⟨off, _, addresses⟩ := (SquadsAddresses.currentAt_ok_iff ..).mp run
  obtain ⟨_, first, call, _, _, call2, _⟩ := (SquadsAddresses.addressesAt_ok_iff ..).mp addresses
  obtain ⟨_, digest, bump, _, _, result⟩ := pda_success_witness call
  obtain ⟨_, digest2, bump2, _, _, result2⟩ := pda_success_witness call2
  have firstMeta := sameRuntime_bytes ((SquadsAddresses.prepared s buf multisig index).writeU8 (buf + 49) bump)
    (buf + 120) digest
  have secondMeta := sameRuntime_bytes ((SquadsAddresses.custodyPrepared first buf multisig).writeU8 (buf + 49) bump2)
    (buf + 120) digest2
  rw [← result] at firstMeta
  rw [← result2] at secondMeta
  exact firstMeta.trans secondMeta

/-- Pure Squads configuration observations are unaffected by writes outside its
serialized header/data and the three original member keys. -/
theorem configuration_of_frame (s t : SvmState) (multisig keyA keyB keyC off : Ptr)
    (bound : multisig.toNat + 320 < 2 ^ 64)
    (frame : ∀ x, inSpan multisig 320 x → t.mem x = s.mem x)
    (keys : readPubkey t keyA = readPubkey s keyA ∧ readPubkey t keyB = readPubkey s keyB ∧
      readPubkey t keyC = readPubkey s keyC)
    (facts : Squads.ConfigurationFacts s multisig keyA keyB keyC off) :
    Squads.ConfigurationFacts t multisig keyA keyB keyC off := by
  have offset (k : UInt64) (small : k.toNat ≤ 320) :
      (multisig + k).toNat = multisig.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have byte (k : UInt64) (fits : k.toNat < 320) :
      t.readU8 (multisig + k) = s.readU8 (multisig + k) := by
    apply frame
    have natOff := offset k (by omega)
    change multisig.toNat ≤ (multisig + k).toNat ∧ (multisig + k).toNat < multisig.toNat + 320
    rw [natOff]
    omega
  have range (k : UInt64) (n : Nat) (fits : k.toNat + n ≤ 320) :
      ∀ x : Ptr, (multisig + k).toNat ≤ x.toNat ∧ x.toNat < (multisig + k).toNat + n → t.mem x = s.mem x := by
    intro x inside
    apply frame
    have natOff := offset k (by omega)
    change (multisig + k).toNat ≤ x.toNat ∧ x.toNat < (multisig + k).toNat + n at inside
    rw [natOff] at inside
    change multisig.toNat ≤ x.toNat ∧ x.toNat < multisig.toNat + 320
    omega
  have word16 (k : UInt64) (fits : k.toNat + 2 ≤ 320) :
      t.readU16 (multisig + k) = s.readU16 (multisig + k) :=
    readU16_eq_of_memEqRange (by rw [offset k (by omega)]; omega) (range k 2 fits)
  have word32 (k : UInt64) (fits : k.toNat + 4 ≤ 320) :
      t.readU32 (multisig + k) = s.readU32 (multisig + k) :=
    readU32_eq_of_memEqRange (by rw [offset k (by omega)]; omega) (range k 4 fits)
  have word64 (k : UInt64) (fits : k.toNat + 8 ≤ 320) :
      t.readU64 (multisig + k) = s.readU64 (multisig + k) :=
    readU64_eq_of_memEqRange (by rw [offset k (by omega)]; omega) (range k 8 fits)
  have pubkey (k : UInt64) (fits : k.toNat + 32 ≤ 320) :
      readPubkey t (multisig + k) = readPubkey s (multisig + k) :=
    readPubkey_eq_of_memEqRange (by rw [offset k (by omega)]; omega) (range k 32 fits)
  have marker : t.mem multisig = s.mem multisig := frame multisig (by
    change multisig.toNat ≤ multisig.toNat ∧ multisig.toNat < multisig.toNat + 320
    omega)
  unfold Squads.ConfigurationFacts Squads.memberStart Squads.bumpOffset at facts ⊢
  simp only [AccountView.dataPtr, AccountView.ownerPtr, ABI.accDataOffset, ABI.accOwnerOffset,
    UInt64.add_assoc, UInt64.reduceAdd, byte 182 (by decide)] at facts ⊢
  cases tag : s.readU8 (multisig + 182) == 0 <;>
    simp (disch := decide) only [tag, Bool.false_eq_true, ↓reduceIte,
      Squads.PinnedOwner, Squads.ZeroKey, ABI.accIsExecutableOffset, ABI.accDataLenOffset,
      UInt64.add_assoc, UInt64.reduceAdd, byte, word16, word32, word64, pubkey,
      marker, keys.1, keys.2.1, keys.2.2] at facts ⊢ <;> exact facts

/-- Construction of the actual rent/Squads prefix from original account facts.
Canonical PDA existence is an explicit cryptographic/runtime premise; no
successful validation, initializer execution or post-state invariant is assumed. -/
theorem create_prefix_from_original (buffer input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (programId : Ptr) (multisigBump custodyBump : UInt8)
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s)
    (preflight : CreationPreflight s input vault recipient keyA keyB keyC system instructions ix programId)
    (workspace : buffer.toNat + 448 < ACC_MEM_LO.toNat) (nonzero : buffer ≠ 0)
    (aligned : buffer.toNat % 8 = 0)
    (accounts : ∀ p, p = vault ∨ p = recipient ∨ p = multisig ∨ p = keyA ∨ p = keyB ∨ p = keyC →
      ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64)
    (ixAbove : ACC_MEM_LO.toNat ≤ ix.ptr.toNat) (ixBound : ix.ptr.toNat + 2 < 2 ^ 64)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (funded : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (s.readU64 (vault + ABI.accLamportsOffset)).toNat)
    (configuration : Squads.ConfigurationFacts s multisig (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (Squads.bumpOffset s multisig))
    (geometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset s multisig))
    (marker : s.mem recipient = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (SquadsAddresses.namespaceBytes ++ SquadsAddresses.namespaceBytes ++
        s.readBytes (AccountView.dataPtr multisig + 8) 32)
      SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump)
    (custodyPda : tryFindPda
      (SquadsAddresses.namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++
        SquadsAddresses.vaultLabelBytes ++ [s.readU8 (ix.ptr + 1)])
      SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr recipient) 32, custodyBump)) :
    ∃ ready,
      createVaultAt buffer input s =
        initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId ready ∧
      SameRuntime s ready ∧ (∀ x, ¬ inSpan buffer 184 x → ready.mem x = s.mem x) := by
  have accBound : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have bound : buffer.toNat + 448 < 2 ^ 64 := by omega
  have stack : buffer.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨reserve, rented, rentRun, reserveValue⟩ :=
    vaultReserveAt_succeeds buffer s nonzero stack aligned supported
  have rentedState := vaultReserveAt_state nonzero stack aligned rentRun
  have frame (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat) : rented.mem x = s.mem x := by
    rw [rentedState]
    apply SvmState.writeBytes_mem_outside
    · rw [RentSysvar.toBytes_length]; omega
    · rw [RentSysvar.toBytes_length]; omega
  have agV := accounts vault (Or.inl rfl)
  have agR := accounts recipient (Or.inr (Or.inl rfl))
  have agM := accounts multisig (Or.inr (Or.inr (Or.inl rfl)))
  have agA := accounts keyA (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have agB := accounts keyB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have agC := accounts keyC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have span (p : Ptr) (g : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64)
      (x : Ptr) (inside : inSpan p 320 x) : rented.mem x = s.mem x := by
    apply frame
    have lo := inside.1
    omega
  have bytes (p : Ptr) (g : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64)
      (off : UInt64) (n : Nat) (fits : off.toNat + n ≤ 320) :
      rented.readBytes (p + off) n = s.readBytes (p + off) n := by
    have natOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by rw [natOff]; omega)
    intro x lo _
    apply frame
    rw [natOff] at lo
    omega
  have key (p : Ptr) (g : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64) :
      readPubkey rented (AccountView.keyPtr p) = readPubkey s (AccountView.keyPtr p) := by
    have natOff : (p + 8).toNat = p.toNat + 8 :=
      u64_add_toNat_noWrap (by change p.toNat + 8 < 2 ^ 64; omega)
    apply readPubkey_eq_of_memEqRange (by change (p + 8).toNat + 32 ≤ 2 ^ 64; rw [natOff]; omega)
    intro x inside
    apply frame
    change (p + 8).toNat ≤ x.toNat ∧ x.toNat < (p + 8).toNat + 32 at inside
    rw [natOff] at inside
    omega
  have byte (p : Ptr) (g : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64)
      (off : UInt64) (fits : off.toNat < 320) :
      rented.readU8 (p + off) = s.readU8 (p + off) := by
    apply frame
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have configRented := configuration_of_frame s rented multisig (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (Squads.bumpOffset s multisig)
    agM.2 (span multisig agM) ⟨key keyA agA, key keyB agB, key keyC agC⟩ configuration
  have bumpEq : Squads.bumpOffset rented multisig = Squads.bumpOffset s multisig := by
    unfold Squads.bumpOffset
    simp only [AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, byte multisig agM 182 (by decide)]
  have bumpBound : (Squads.bumpOffset s multisig).toNat ≤ 127 := by
    unfold Squads.bumpOffset
    split <;> decide
  have stored : rented.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump := by
    have h := byte multisig agM (88 + Squads.bumpOffset s multisig) (by
      rw [u64_add_toNat_noWrap (by change 88 + (Squads.bumpOffset s multisig).toNat < 2 ^ 64; omega)]
      change 88 + (Squads.bumpOffset s multisig).toNat < 320
      omega)
    have original : s.readU8 (multisig + (88 + Squads.bumpOffset s multisig)) = multisigBump := by
      simpa only [AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc] using storedBump
    simpa only [AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc] using h.trans original
  have index : rented.readU8 (ix.ptr + 1) = s.readU8 (ix.ptr + 1) := by
    apply frame
    rw [u64_add_toNat_noWrap (by change ix.ptr.toNat + 1 < 2 ^ 64; omega)]
    change ACC_MEM_LO.toNat ≤ ix.ptr.toNat + 1
    omega
  have mCreate : rented.readBytes (AccountView.dataPtr multisig + 8) 32 = s.readBytes (AccountView.dataPtr multisig + 8) 32 := by
    simpa only [AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd] using bytes multisig agM 96 32 (by decide)
  have mKey : rented.readBytes (AccountView.keyPtr multisig) 32 = s.readBytes (AccountView.keyPtr multisig) 32 := bytes multisig agM 8 32 (by decide)
  have rKey : rented.readBytes (AccountView.keyPtr recipient) 32 = s.readBytes (AccountView.keyPtr recipient) 32 := bytes recipient agR 8 32 (by decide)
  have n80 : (buffer + squadsWorkspaceOff + 56).toNat = buffer.toNat + 80 := by
    simp only [squadsWorkspaceOff, UInt64.add_assoc, UInt64.reduceAdd]
    exact u64_add_toNat_noWrap (by change buffer.toNat + 80 < 2 ^ 64; omega)
  have squadsAlign : (buffer + squadsWorkspaceOff + 56).toNat % 8 = 0 := by
    rw [n80, Nat.add_mod, aligned]
  obtain ⟨ready, squadsRun⟩ := SquadsAddresses.currentAt_succeeds rented (buffer + squadsWorkspaceOff)
    multisig recipient (AccountView.keyPtr keyA) (AccountView.keyPtr keyB) (AccountView.keyPtr keyC)
    (s.readU8 (ix.ptr + 1)) (Squads.bumpOffset s multisig) multisigBump custodyBump
    configRented geometry squadsAlign ((frame recipient agR.1).trans marker)
    (by rw [mCreate, mKey]; exact multisigPda) stored (by rw [mKey, rKey]; exact custodyPda)
  have n72 : (vault + ABI.accLamportsOffset).toNat = vault.toNat + 72 :=
    u64_add_toNat_noWrap (by change vault.toNat + 72 < 2 ^ 64; omega)
  have balance : rented.readU64 (vault + ABI.accLamportsOffset) = s.readU64 (vault + ABI.accLamportsOffset) := by
    apply readU64_eq_of_memEqRange (by rw [n72]; omega)
    intro x inside
    apply frame
    have lo := inside.1
    rw [n72] at lo
    omega
  have fundedRented : reserve ≤ rented.readU64 (vault + ABI.accLamportsOffset) := by
    rw [balance]
    exact UInt64.le_iff_toNat_le.mpr (by rw [reserveValue]; exact funded)
  have positive : 0 < rented.readU64 (vault + ABI.accLamportsOffset) := by
    apply UInt64.lt_iff_toNat_lt.mpr
    change 0 < _
    rw [balance]
    have h := effectiveReserve_positive s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits
    omega
  refine ⟨ready, ?_, ?_, ?_⟩
  · rw [create_preflight_reduce buffer input s vault recipient multisig keyA keyB keyC system instructions ix programId parsed preflight]
    simp only [Bind.bind, SolanaM.bind, rentRun, AccountView.lamports, rawLoadU64,
      SolanaM.require, fundedRented, positive, decide_true, Bool.true_and, ↓reduceIte,
      SolanaM.pure, loadU8, rawLoadU8, index, squadsRun]
  · have rentSame : SameRuntime s rented := by rw [rentedState]; exact sameRuntime_bytes ..
    exact rentSame.trans (squads_runtime squadsRun)
  · have geometryRented : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
        multisig recipient (Squads.bumpOffset rented multisig) := by rw [bumpEq]; exact geometry
    obtain ⟨_, _, _, _, _, _, preserved⟩ := SquadsAddresses.currentAt_canonical geometryRented squadsRun
    intro x outside
    have n24 : (buffer + squadsWorkspaceOff).toNat = buffer.toNat + 24 :=
      u64_add_toNat_noWrap (by change buffer.toNat + 24 < 2 ^ 64; omega)
    have small : ¬ inSpan (buffer + squadsWorkspaceOff) 160 x := by
      change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 184) at outside
      change ¬ ((buffer + squadsWorkspaceOff).toNat ≤ x.toNat ∧ x.toNat < (buffer + squadsWorkspaceOff).toNat + 160)
      rw [n24]
      omega
    rw [preserved x small, rentedState]
    apply SvmState.writeBytes_mem_outside
    · rw [RentSysvar.toBytes_length]; omega
    · rw [RentSysvar.toBytes_length]
      change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 184) at outside
      omega

/-- Complete prefix construction from initial valid serialization. Strict parsing,
all preflight checks, rent, and both Squads address checks are derived; the
initializer remains an unconstrained continuation, so this covers every outcome. -/
theorem create_prefix_from_serialized (buffer input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (programId : Ptr) (multisigBump custodyBump : UInt8)
    (specs : List SerializedAccSpec) (layout : ValidSerializedInput s input specs 2)
    (count : specs.length = 8)
    (markers : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker)
    (slots : vault = accPtr input specs 0 ∧ recipient = accPtr input specs 1 ∧
      multisig = accPtr input specs 2 ∧ keyA = accPtr input specs 3 ∧ keyB = accPtr input specs 4 ∧
      keyC = accPtr input specs 5 ∧ system = accPtr input specs 6 ∧ instructions = accPtr input specs 7 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := 2 } ∧ programId = afterAccsPtr input specs + 8 + 2)
    (preflight : CreationPreflight s input vault recipient keyA keyB keyC system instructions ix programId)
    (workspace : buffer.toNat + 448 < ACC_MEM_LO.toNat) (nonzero : buffer ≠ 0)
    (aligned : buffer.toNat % 8 = 0)
    (accounts : ∀ p, p = vault ∨ p = recipient ∨ p = multisig ∨ p = keyA ∨ p = keyB ∨ p = keyC →
      ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64)
    (ixAbove : ACC_MEM_LO.toNat ≤ ix.ptr.toNat) (ixBound : ix.ptr.toNat + 2 < 2 ^ 64)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (funded : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
      (s.readU64 (vault + ABI.accLamportsOffset)).toNat)
    (configuration : Squads.ConfigurationFacts s multisig (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (Squads.bumpOffset s multisig))
    (geometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
      multisig recipient (Squads.bumpOffset s multisig))
    (marker : s.mem recipient = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (SquadsAddresses.namespaceBytes ++ SquadsAddresses.namespaceBytes ++
        s.readBytes (AccountView.dataPtr multisig + 8) 32)
      SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump)
    (custodyPda : tryFindPda
      (SquadsAddresses.namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++
        SquadsAddresses.vaultLabelBytes ++ [s.readU8 (ix.ptr + 1)])
      SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr recipient) 32, custodyBump)) :
    ∃ ready,
      createVaultAt buffer input s =
        initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId ready ∧
      SameRuntime s ready ∧ (∀ x, ¬ inSpan buffer 184 x → ready.mem x = s.mem x) := by
  obtain ⟨v, r, m, a, b, c, sy, ins, ixEq, pid⟩ := slots
  have parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s := by
    rw [v, r, m, a, b, c, sy, ins, ixEq, pid]
    exact creation_parse s input specs layout count markers
  exact create_prefix_from_original buffer input s vault recipient multisig keyA keyB keyC system instructions
    ix programId multisigBump custodyBump parsed preflight workspace nonzero aligned accounts ixAbove ixBound
    supported funded configuration geometry marker multisigPda storedBump custodyPda

end VaultV1.Proofs.Create
