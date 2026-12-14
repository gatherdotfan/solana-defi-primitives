import VaultV1.Proofs.SquadsAddressCustody

open LeanSVM LeanSVM.Verify VaultV1.Squads
namespace VaultV1.Proofs.SquadsAddresses

private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

/-- Ordinary runtime pointer geometry only: no memory contents or PDA identity
are postulated here. -/
structure ExternalSpan (buf p : Ptr) (n : Nat) : Prop where
  nonzero : p ≠ 0
  bound : p.toNat + n ≤ 2 ^ 64
  separate : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → ¬ inSpan buf 160 x

structure AddressGeometryAt (buf : Ptr) (multisig custody : AccountView)
    (bumpOff : UInt64) : Prop where
  bound : buf.toNat + 160 < 2 ^ 64
  bufferNonzero : buf ≠ 0
  createKey : ExternalSpan buf (AccountView.dataPtr multisig + 8) 32
  multisigKey : ExternalSpan buf (AccountView.keyPtr multisig) 32
  custodyKey : ExternalSpan buf (AccountView.keyPtr custody) 32
  storedBump : ExternalSpan buf (AccountView.dataPtr multisig + bumpOff) 1

private theorem external_disjoint {buf p : Ptr} {n : Nat} (h : ExternalSpan buf p n)
    (hn : 0 < n) :
    buf.toNat + 160 ≤ p.toNat ∨ p.toNat + n ≤ buf.toNat := by
  by_cases good : buf.toNat + 160 ≤ p.toNat ∨ p.toNat + n ≤ buf.toNat
  · exact good
  apply False.elim
  have bad := good
  have a : p.toNat < buf.toNat + 160 := by omega
  have b : buf.toNat < p.toNat + n := by omega
  by_cases order : buf.toNat ≤ p.toNat
  · have no := h.separate p (by omega) (by omega)
    exact no ⟨order, a⟩
  · have no := h.separate buf (by omega) b
    exact no ⟨Nat.le_refl _, by change buf.toNat < buf.toNat + 160; omega⟩

private theorem offset_nonzero (buf off : Ptr) (bound : buf.toNat + 160 < 2 ^ 64)
    (lo : 0 < off.toNat) (hi : off.toNat ≤ 160) : buf + off ≠ 0 := by
  have natOff := u64_add_toNat_noWrap (a := buf) (b := off) (by omega)
  intro zero
  rw [zero] at natOff
  change 0 = buf.toNat + off.toNat at natOff
  omega

theorem output_bytes (s : SvmState) (buf : Ptr) (digest : List UInt8) (bump : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32) :
    (pdaOutput s buf digest bump).readBytes (buf + 120) 32 = digest := by
  have addrNat : (buf + 120).toNat = buf.toNat + 120 :=
    u64_add_toNat_noWrap (by change buf.toNat + 120 < 2 ^ 64; omega)
  have exactBytes := SvmState.readBytes_writeBytes_same (s.writeU8 (buf + 49) bump)
    (buf + 120) digest (by rw [length, addrNat]; omega)
  simpa only [length, pdaOutput] using exactBytes

theorem output_bump (s : SvmState) (buf : Ptr) (digest : List UInt8) (bump : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32) :
    (pdaOutput s buf digest bump).readU8 (buf + 49) = bump := by
  have addrNat : (buf + 120).toNat = buf.toNat + 120 :=
    u64_add_toNat_noWrap (by change buf.toNat + 120 < 2 ^ 64; omega)
  have bumpNat : (buf + 49).toNat = buf.toNat + 49 :=
    u64_add_toNat_noWrap (by change buf.toNat + 49 < 2 ^ 64; omega)
  change ((s.writeU8 (buf + 49) bump).writeBytes (buf + 120) digest).mem (buf + 49) = _
  rw [SvmState.writeBytes_mem_outside _ _ _ _ (by rw [length, addrNat]; omega)
    (by rw [length, addrNat, bumpNat]; omega)]
  exact readU8_writeU8_same ..

theorem first_output_original (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (digest : List UInt8) (bump : UInt8) (p : Ptr) (n : Nat)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (external : ExternalSpan buf p n) :
    (pdaOutput (prepared s buf multisig index) buf digest bump).readBytes p n = s.readBytes p n := by
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ external.bound
  intro x lo hi
  have outside := external.separate x lo hi
  rw [pda_output_scratch_frame _ _ _ _ _ bound length outside,
    prepared_frame _ _ _ _ _ bound outside]

private theorem key_eq_bytes (s : SvmState) (p q : Ptr)
    (eq : readPubkey s p = readPubkey s q) : s.readBytes p 32 = s.readBytes q 32 := by
  rw [← bytes_read, ← bytes_read, memReadBytes_32_eq_pubkeyToBytes,
    memReadBytes_32_eq_pubkeyToBytes, eq]

/-- Actual successful validation binds BOTH original account keys and the
original stored multisig bump to the exact canonical searches under all 32
pinned production-program bytes. It also frames every byte outside scratch. -/
theorem addressesAt_canonical {s t : SvmState} {buf : Ptr} {multisig custody : AccountView}
    {index : UInt8} {bumpOff : UInt64}
    (geometry : AddressGeometryAt buf multisig custody bumpOff)
    (run : validateAddressesAt buf multisig custody index bumpOff s = .ok () t) :
    ∃ multisigBump custodyBump,
      tryFindPda (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
        programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump) ∧
      s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump ∧
      tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
        programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump) ∧
      ∀ x, ¬ inSpan buf 160 x → t.mem x = s.mem x := by
  have bound : buf.toNat + 160 < 2 ^ 64 := geometry.bound
  obtain ⟨_, first, call, keyEq, bumpEq, call2, keyEq2⟩ := (addressesAt_ok_iff ..).mp run
  obtain ⟨bytes, digest, bump, decoded, found, result⟩ := Create.pda_success_witness call
  change decodeSignerSeedGroup (prepared s buf multisig index).mem (buf + 56) 3 = some bytes at decoded
  rw [multisig_seed_bytes s buf multisig index bound geometry.createKey.bound
    (external_disjoint geometry.createKey (by decide))
    (offset_nonzero buf 32 bound (by decide) (by decide)) geometry.createKey.nonzero] at decoded
  have byteEq := Option.some.inj decoded
  rw [← byteEq, prepared_program s buf multisig index bound] at found
  obtain ⟨_, _, _, length, _, _⟩ := tryFindPda_some_spec _ _ found
  change first = pdaOutput (prepared s buf multisig index) buf digest bump at result
  have original := first_output_original s buf multisig index digest bump (AccountView.keyPtr multisig) 32
    bound length geometry.multisigKey
  rw [← result] at original
  have output := output_bytes (prepared s buf multisig index) buf digest bump bound length
  rw [← result] at output
  have digestEq : s.readBytes (AccountView.keyPtr multisig) 32 = digest :=
    original.symm.trans ((key_eq_bytes first _ _ keyEq).trans output)
  have originalBump := first_output_original s buf multisig index digest bump
    (AccountView.dataPtr multisig + bumpOff) 1 bound length geometry.storedBump
  rw [← result] at originalBump
  change [first.readU8 (AccountView.dataPtr multisig + bumpOff)] =
    [s.readU8 (AccountView.dataPtr multisig + bumpOff)] at originalBump
  have bumpOriginal := List.cons.inj originalBump |>.1
  have outputBump := output_bump (prepared s buf multisig index) buf digest bump bound length
  rw [← result] at outputBump
  have bumpBinding : s.readU8 (AccountView.dataPtr multisig + bumpOff) = bump :=
    bumpOriginal.symm.trans (bumpEq.trans outputBump)
  obtain ⟨bytes2, digest2, bump2, decoded2, found2, result2⟩ := Create.pda_success_witness call2
  rw [result] at decoded2 found2 result2
  change decodeSignerSeedGroup (secondInput s buf multisig index digest bump).mem (buf + 56) 4 = some bytes2 at decoded2
  rw [custody_seed_bytes s buf multisig index digest bump bound length geometry.multisigKey.bound
    (external_disjoint geometry.multisigKey (by decide))
    (offset_nonzero buf 32 bound (by decide) (by decide))
    (offset_nonzero buf 40 bound (by decide) (by decide))
    (offset_nonzero buf 48 bound (by decide) (by decide)) geometry.multisigKey.nonzero] at decoded2
  have bytesEq2 := Option.some.inj decoded2
  change tryFindPda bytes2 ((secondInput s buf multisig index digest bump).readBytes buf 32) = _ at found2
  rw [← bytesEq2, second_input_program _ _ _ _ _ _ bound length] at found2
  obtain ⟨_, _, _, length2, _, _⟩ := tryFindPda_some_spec _ _ found2
  change t = pdaOutput (secondInput s buf multisig index digest bump) buf digest2 bump2 at result2
  have frame (x : Ptr) (outside : ¬ inSpan buf 160 x) : t.mem x = s.mem x := by
    rw [result2, pda_output_scratch_frame _ _ _ _ _ bound length2 outside,
      second_input_frame _ _ _ _ _ _ _ bound length outside]
  have original2 : t.readBytes (AccountView.keyPtr custody) 32 = s.readBytes (AccountView.keyPtr custody) 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ geometry.custodyKey.bound
    intro x lo hi
    exact frame x (geometry.custodyKey.separate x lo hi)
  have output2 := output_bytes (secondInput s buf multisig index digest bump) buf digest2 bump2 bound length2
  rw [← result2] at output2
  have digestEq2 : s.readBytes (AccountView.keyPtr custody) 32 = digest2 :=
    original2.symm.trans ((key_eq_bytes t _ _ keyEq2).trans output2)
  exact ⟨bump, bump2, by simpa only [digestEq] using found,
    bumpBinding, by simpa only [digestEq2] using found2, frame⟩



private theorem bytes_eq_key (s : SvmState) (p q : Ptr)
    (eq : s.readBytes p 32 = s.readBytes q 32) : readPubkey s p = readPubkey s q := by
  apply pubkeyToBytes_injective
  simpa only [← memReadBytes_32_eq_pubkeyToBytes, bytes_read] using eq

/-- Constructive syscall bridge. The existence premise is the runtime's actual
canonical PDA-search result over already-derived input bytes, not a presumed
successful program execution or a presumed post-state invariant. -/
theorem pda_call_succeeds (s : SvmState) (buf count : Ptr) (bytes digest : List UInt8)
    (bump : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) (nonzero : buf ≠ 0)
    (aligned : (buf + 56).toNat % 8 = 0) (countOK : count = 3 ∨ count = 4)
    (decoded : decodeSignerSeedGroup s.mem (buf + 56) count.toNat = some bytes)
    (found : tryFindPda bytes (s.readBytes buf 32) = some (digest, bump)) :
    sysTryFindProgramAddress (buf + 56) count buf (buf + 120) (buf + 49) s =
      .ok 0 (pdaOutput s buf digest bump) := by
  have seedsNonzero := offset_nonzero buf 56 bound (by decide) (by decide)
  have addressNonzero := offset_nonzero buf 120 bound (by decide) (by decide)
  have bumpNonzero := offset_nonzero buf 49 bound (by decide) (by decide)
  have addressNat : (buf + 120).toNat = buf.toNat + 120 :=
    u64_add_toNat_noWrap (by change buf.toNat + 120 < 2 ^ 64; omega)
  have bumpNat : (buf + 49).toNat = buf.toNat + 49 :=
    u64_add_toNat_noWrap (by change buf.toNat + 49 < 2 ^ 64; omega)
  have countBound : count < MAX_PDA_SEEDS := by
    rcases countOK with rfl | rfl <;> decide
  have countLe : count ≤ MAX_PDA_SEEDS := UInt64.le_of_lt countBound
  obtain ⟨t, run, _⟩ := (sysTryFindProgramAddress_spec (buf + 56) count buf (buf + 120) (buf + 49) s).2
    bytes nonzero countLe (Or.inr ⟨seedsNonzero, aligned⟩) decoded |>.2
      digest bump countBound addressNonzero bumpNonzero (Or.inl (by rw [addressNat, bumpNat]; omega))
      found (by rw [addressNat]; omega)
  obtain ⟨otherBytes, otherDigest, otherBump, decodedOther, foundOther, result⟩ :=
    Create.pda_success_witness run
  have bytesEq : otherBytes = bytes := Option.some.inj (decodedOther.symm.trans decoded)
  subst otherBytes
  have pairEq := Option.some.inj (foundOther.symm.trans found)
  have digestEq := Prod.mk.inj pairEq |>.1
  have bumpEq := Prod.mk.inj pairEq |>.2
  subst otherDigest
  subst otherBump
  simpa only [result, pdaOutput] using run

/-- A concrete successful address-validation execution exists for any geometrically
valid input whose original addresses and stored bump are the canonical runtime
PDA results. Hash/curve search existence and runtime pointer geometry are explicit. -/
theorem addressesAt_succeeds (s : SvmState) (buf : Ptr) (multisig custody : AccountView)
    (index : UInt8) (bumpOff : UInt64) (multisigBump custodyBump : UInt8)
    (geometry : AddressGeometryAt buf multisig custody bumpOff)
    (aligned : (buf + 56).toNat % 8 = 0)
    (marker : s.mem custody = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
      programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump)
    (custodyPda : tryFindPda
      (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
      programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump)) :
    ∃ t, validateAddressesAt buf multisig custody index bumpOff s = .ok () t := by
  have bound : buf.toNat + 160 < 2 ^ 64 := geometry.bound
  let digest := s.readBytes (AccountView.keyPtr multisig) 32
  let digest2 := s.readBytes (AccountView.keyPtr custody) 32
  have length : digest.length = 32 := (tryFindPda_some_spec _ _ multisigPda).2.2.2.1
  have length2 : digest2.length = 32 := (tryFindPda_some_spec _ _ custodyPda).2.2.2.1
  let first := pdaOutput (prepared s buf multisig index) buf digest multisigBump
  let t := pdaOutput (secondInput s buf multisig index digest multisigBump) buf digest2 custodyBump
  refine ⟨t, (addressesAt_ok_iff ..).mpr ⟨marker, first, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply pda_call_succeeds _ _ _ _ _ _ bound geometry.bufferNonzero aligned (Or.inl rfl)
    · exact multisig_seed_bytes s buf multisig index bound geometry.createKey.bound
        (external_disjoint geometry.createKey (by decide))
        (offset_nonzero buf 32 bound (by decide) (by decide)) geometry.createKey.nonzero
    · rw [prepared_program _ _ _ _ bound]
      exact multisigPda
  · apply bytes_eq_key
    exact (first_output_original s buf multisig index digest multisigBump (AccountView.keyPtr multisig) 32
      bound length geometry.multisigKey).trans
      (output_bytes (prepared s buf multisig index) buf digest multisigBump bound length).symm
  · have original := first_output_original s buf multisig index digest multisigBump
      (AccountView.dataPtr multisig + bumpOff) 1 bound length geometry.storedBump
    change [first.readU8 (AccountView.dataPtr multisig + bumpOff)] =
      [s.readU8 (AccountView.dataPtr multisig + bumpOff)] at original
    exact (List.cons.inj original).1.trans
      (storedBump.trans (output_bump (prepared s buf multisig index) buf digest multisigBump bound length).symm)
  · apply pda_call_succeeds _ _ _ _ _ _ bound geometry.bufferNonzero aligned (Or.inr rfl)
    · exact custody_seed_bytes s buf multisig index digest multisigBump bound length
        geometry.multisigKey.bound (external_disjoint geometry.multisigKey (by decide))
        (offset_nonzero buf 32 bound (by decide) (by decide))
        (offset_nonzero buf 40 bound (by decide) (by decide))
        (offset_nonzero buf 48 bound (by decide) (by decide)) geometry.multisigKey.nonzero
    · change tryFindPda _ ((secondInput s buf multisig index digest multisigBump).readBytes buf 32) = _
      rw [second_input_program _ _ _ _ _ _ bound length]
      exact custodyPda
  · apply bytes_eq_key
    have original : t.readBytes (AccountView.keyPtr custody) 32 = digest2 := by
      apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ geometry.custodyKey.bound
      intro x lo hi
      have outside := geometry.custodyKey.separate x lo hi
      change (pdaOutput _ _ _ _).mem x = _
      rw [pda_output_scratch_frame _ _ _ _ _ bound length2 outside,
        second_input_frame _ _ _ _ _ _ _ bound length outside]
    exact original.trans (output_bytes (secondInput s buf multisig index digest multisigBump)
      buf digest2 custodyBump bound length2).symm

/-- Whole successful validator: current configuration facts and both canonical
identities are derived together from the real implementation. -/
theorem currentAt_canonical {s t : SvmState} {buf : Ptr} {multisig custody : AccountView}
    {keyA keyB keyC : Ptr} {index : UInt8}
    (geometry : AddressGeometryAt buf multisig custody (Squads.bumpOffset s multisig))
    (run : validateCurrentSquadsAt buf multisig custody keyA keyB keyC index s = .ok () t) :
    Squads.ConfigurationFacts s multisig keyA keyB keyC (Squads.bumpOffset s multisig) ∧
    ∃ multisigBump custodyBump,
      tryFindPda (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
        programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump) ∧
      s.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump ∧
      tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
        programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump) ∧
      ∀ x, ¬ inSpan buf 160 x → t.mem x = s.mem x := by
  obtain ⟨off, facts, addresses⟩ := (currentAt_ok_iff ..).mp run
  have offEq : off = Squads.bumpOffset s multisig := by
    rcases facts with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  subst off
  exact ⟨facts, addressesAt_canonical geometry addresses⟩



/-- Nonvacuity of the composed policy/address validator, for an eligible current
configuration and explicit runtime canonical PDA results. No fresh Squads
creation or transaction history is required by these premises. -/
theorem currentAt_succeeds (s : SvmState) (buf : Ptr) (multisig custody : AccountView)
    (keyA keyB keyC : Ptr) (index : UInt8) (bumpOff : UInt64)
    (multisigBump custodyBump : UInt8)
    (configuration : Squads.ConfigurationFacts s multisig keyA keyB keyC bumpOff)
    (geometry : AddressGeometryAt buf multisig custody bumpOff)
    (aligned : (buf + 56).toNat % 8 = 0)
    (marker : s.mem custody = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
      programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump)
    (custodyPda : tryFindPda
      (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
      programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump)) :
    ∃ t, validateCurrentSquadsAt buf multisig custody keyA keyB keyC index s = .ok () t := by
  obtain ⟨t, run⟩ := addressesAt_succeeds s buf multisig custody index bumpOff multisigBump custodyBump
    geometry aligned marker multisigPda storedBump custodyPda
  exact ⟨t, (currentAt_ok_iff ..).mpr ⟨bumpOff, configuration, run⟩⟩



private theorem writeBytes_metadata (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    (s.writeBytes p bytes).stackSp = s.stackSp ∧
    (s.writeBytes p bytes).cpiHandler = s.cpiHandler ∧
    (s.writeBytes p bytes).rent = s.rent := by
  induction bytes generalizing s p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons byte rest ih => exact ih (s.writeU8 p byte) (p + 1)

/-- The caller-owned validator performs no allocation and preserves the CPI
handler and rent metadata. These equalities follow from actual syscall outputs,
without a stack-geometry or canonical-address assumption. -/
theorem addressesAt_metadata {s t : SvmState} {buf : Ptr}
    {multisig custody : AccountView} {index : UInt8} {bumpOff : UInt64}
    (run : validateAddressesAt buf multisig custody index bumpOff s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  obtain ⟨_, first, call, _, _, call2, _⟩ := (addressesAt_ok_iff ..).mp run
  obtain ⟨_, digest, bump, _, _, result⟩ := Create.pda_success_witness call
  obtain ⟨_, digest2, bump2, _, _, result2⟩ := Create.pda_success_witness call2
  have firstMeta := writeBytes_metadata ((prepared s buf multisig index).writeU8 (buf + 49) bump)
    (buf + 120) digest
  have secondMeta := writeBytes_metadata ((custodyPrepared first buf multisig).writeU8 (buf + 49) bump2)
    (buf + 120) digest2
  rw [← result] at firstMeta
  rw [← result2] at secondMeta
  exact ⟨secondMeta.1.trans firstMeta.1,
    secondMeta.2.1.trans firstMeta.2.1, secondMeta.2.2.trans firstMeta.2.2⟩

theorem currentAt_metadata {s t : SvmState} {buf : Ptr}
    {multisig custody : AccountView} {keyA keyB keyC : Ptr} {index : UInt8}
    (run : validateCurrentSquadsAt buf multisig custody keyA keyB keyC index s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  obtain ⟨_, _, addresses⟩ := (currentAt_ok_iff ..).mp run
  exact addressesAt_metadata addresses

/-- Exact reduction of the convenience wrapper to its authoritative caller-owned
implementation and the actual aligned 160-byte stack allocation. -/
theorem addresses_wrapper_run (s : SvmState) (multisig custody : AccountView)
    (index : UInt8) (bumpOff : UInt64) :
    validateAddresses multisig custody index bumpOff s =
      validateAddressesAt (s.stackSp - 160) multisig custody index bumpOff
        {s with stackSp := s.stackSp - 160} := by
  rfl

theorem addresses_metadata {s t : SvmState}
    {multisig custody : AccountView} {index : UInt8} {bumpOff : UInt64}
    (run : validateAddresses multisig custody index bumpOff s = .ok () t) :
    t.stackSp = s.stackSp - 160 ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  rw [addresses_wrapper_run] at run
  exact addressesAt_metadata run

abbrev AddressGeometry (s : SvmState) (multisig custody : AccountView) (bumpOff : UInt64) : Prop :=
  AddressGeometryAt (s.stackSp - 160) multisig custody bumpOff

theorem current_ok_iff (s t : SvmState) (multisig custody : AccountView)
    (keyA keyB keyC : Ptr) (index : UInt8) :
    validateCurrentSquads multisig custody keyA keyB keyC index s = .ok () t ↔
    ∃ bumpOff, Squads.ConfigurationFacts s multisig keyA keyB keyC bumpOff ∧
      validateAddresses multisig custody index bumpOff s = .ok () t := by
  simp only [validateCurrentSquads, bind_ok_iff, Squads.configuration_ok_iff]
  constructor
  · rintro ⟨off, middle, ⟨facts, rfl⟩, run⟩
    exact ⟨off, facts, run⟩
  · rintro ⟨off, facts, run⟩
    exact ⟨off, s, ⟨facts, rfl⟩, run⟩

theorem addresses_canonical {s t : SvmState} {multisig custody : AccountView}
    {index : UInt8} {bumpOff : UInt64}
    (geometry : AddressGeometry s multisig custody bumpOff)
    (run : validateAddresses multisig custody index bumpOff s = .ok () t) :
    ∃ multisigBump custodyBump,
      tryFindPda (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
        programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump) ∧
      s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump ∧
      tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
        programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump) ∧
      ∀ x, ¬ inSpan (s.stackSp - 160) 160 x → t.mem x = s.mem x := by
  rw [addresses_wrapper_run] at run
  exact addressesAt_canonical (s := {s with stackSp := s.stackSp - 160}) geometry run

theorem addresses_succeeds (s : SvmState) (multisig custody : AccountView)
    (index : UInt8) (bumpOff : UInt64) (multisigBump custodyBump : UInt8)
    (geometry : AddressGeometry s multisig custody bumpOff)
    (aligned : (s.stackSp - 160 + 56).toNat % 8 = 0)
    (marker : s.mem custody = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
      programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump)
    (custodyPda : tryFindPda
      (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
      programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump)) :
    ∃ t, validateAddresses multisig custody index bumpOff s = .ok () t := by
  rw [addresses_wrapper_run]
  exact addressesAt_succeeds {s with stackSp := s.stackSp - 160} (s.stackSp - 160)
    multisig custody index bumpOff multisigBump custodyBump geometry aligned marker
    multisigPda storedBump custodyPda

theorem current_metadata {s t : SvmState} {multisig custody : AccountView}
    {keyA keyB keyC : Ptr} {index : UInt8}
    (run : validateCurrentSquads multisig custody keyA keyB keyC index s = .ok () t) :
    t.stackSp = s.stackSp - 160 ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  obtain ⟨_, _, addresses⟩ := (current_ok_iff ..).mp run
  exact addresses_metadata addresses

/-- Whole successful validator: current configuration facts and both canonical
identities are derived together from the real implementation. -/
theorem current_canonical {s t : SvmState} {multisig custody : AccountView}
    {keyA keyB keyC : Ptr} {index : UInt8}
    (geometry : AddressGeometry s multisig custody (Squads.bumpOffset s multisig))
    (run : validateCurrentSquads multisig custody keyA keyB keyC index s = .ok () t) :
    Squads.ConfigurationFacts s multisig keyA keyB keyC (Squads.bumpOffset s multisig) ∧
    ∃ multisigBump custodyBump,
      tryFindPda (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
        programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump) ∧
      s.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump ∧
      tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
        programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump) ∧
      ∀ x, ¬ inSpan (s.stackSp - 160) 160 x → t.mem x = s.mem x := by
  obtain ⟨off, facts, addresses⟩ := (current_ok_iff ..).mp run
  have offEq : off = Squads.bumpOffset s multisig := by
    rcases facts with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  subst off
  exact ⟨facts, addresses_canonical geometry addresses⟩



/-- Nonvacuity of the composed policy/address validator, for an eligible current
configuration and explicit runtime canonical PDA results. No fresh Squads
creation or transaction history is required by these premises. -/
theorem current_succeeds (s : SvmState) (multisig custody : AccountView)
    (keyA keyB keyC : Ptr) (index : UInt8) (bumpOff : UInt64)
    (multisigBump custodyBump : UInt8)
    (configuration : Squads.ConfigurationFacts s multisig keyA keyB keyC bumpOff)
    (geometry : AddressGeometry s multisig custody bumpOff)
    (aligned : (s.stackSp - 160 + 56).toNat % 8 = 0)
    (marker : s.mem custody = ABI.nonDupMarker)
    (multisigPda : tryFindPda
      (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32)
      programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump))
    (storedBump : s.readU8 (AccountView.dataPtr multisig + bumpOff) = multisigBump)
    (custodyPda : tryFindPda
      (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++ vaultLabelBytes ++ [index])
      programBytes = some (s.readBytes (AccountView.keyPtr custody) 32, custodyBump)) :
    ∃ t, validateCurrentSquads multisig custody keyA keyB keyC index s = .ok () t := by
  obtain ⟨t, run⟩ := addresses_succeeds s multisig custody index bumpOff multisigBump custodyBump
    geometry aligned marker multisigPda storedBump custodyPda
  exact ⟨t, (current_ok_iff ..).mpr ⟨bumpOff, configuration, run⟩⟩

end VaultV1.Proofs.SquadsAddresses
