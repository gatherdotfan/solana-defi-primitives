import VaultV1.Proofs.Squads
import VaultV1.Proofs.CreateInitialization

open LeanSVM LeanSVM.Verify VaultV1.Squads

namespace VaultV1.Proofs.SquadsAddresses

/-! This module follows the actual stack marshalling and both PDA syscalls.
Runtime memory geometry and the SDK hash/curve model remain explicit boundaries.
No claim is made about the deployed Squads binary or its upgrade authority. -/

def prepared (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) : SvmState :=
  let s := s.writeU64 (buf + 0) 0x6823e247cec48106
  let s := s.writeU64 (buf + 8) 0x09af87c85e55b1b8
  let s := s.writeU64 (buf + 16) 0xf5a36cb6fb7efc2e
  let s := s.writeU64 (buf + 24) 0xa8b79cacd468bf2f
  let s := s.writeU64 (buf + 32) 0x67697369746c756d
  let s := s.writeU64 (buf + 40) 0x000000746c756176
  let s := s.writeU8 (buf + 48) index
  let s := s.writeU64 (buf + 56) (buf + 32)
  let s := s.writeU64 (buf + 64) 8
  let s := s.writeU64 (buf + 72) (buf + 32)
  let s := s.writeU64 (buf + 80) 8
  let s := s.writeU64 (buf + 88) (AccountView.dataPtr multisig + 8)
  s.writeU64 (buf + 96) 32

def custodyPrepared (s : SvmState) (buf : Ptr) (multisig : AccountView) : SvmState :=
  let s := s.writeU64 (buf + 72) (AccountView.keyPtr multisig)
  let s := s.writeU64 (buf + 80) 32
  let s := s.writeU64 (buf + 88) (buf + 40)
  let s := s.writeU64 (buf + 96) 5
  let s := s.writeU64 (buf + 104) (buf + 48)
  s.writeU64 (buf + 112) 1

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩; cases u; exact h
  · exact fun h => ⟨(), h⟩

/-- An exact, bidirectional characterization of the actual address validator.
The two remaining state transitions are the actual PDA syscalls. -/
theorem addressesAt_ok_iff (s t : SvmState) (buf : Ptr) (multisig custody : AccountView)
    (index : UInt8) (bumpOff : UInt64) :
    validateAddressesAt buf multisig custody index bumpOff s = .ok () t ↔
    s.mem custody = ABI.nonDupMarker ∧
      ∃ first,
      sysTryFindProgramAddress (buf + 56) 3 buf (buf + 120) (buf + 49)
        (prepared s buf multisig index) = .ok 0 first ∧
      readPubkey first (AccountView.keyPtr multisig) = readPubkey first (buf + 120) ∧
      first.readU8 (AccountView.dataPtr multisig + bumpOff) = first.readU8 (buf + 49) ∧
      sysTryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49)
        (custodyPrepared first buf multisig) = .ok 0 t ∧
      readPubkey t (AccountView.keyPtr custody) = readPubkey t (buf + 120) := by
  simp [validateAddressesAt, bind_ok_iff, unit_exists, requireNonDup_ok_iff,
    storeU64_ok_iff, storeU8_ok_iff, require_ok_iff,
    requireKeyEq_ok_iff, loadU8_ok_iff, tryFindProgramAddress, prepared,
    custodyPrepared, UInt64.add_assoc, and_assoc]
  intro _marker
  constructor
  · rintro ⟨rc, first, call, rfl, key, bump, rc2, final, call2, rfl, key2, rfl⟩
    exact ⟨first, call, key, bump, call2, key2⟩
  · rintro ⟨first, call, key, bump, call2, key2⟩
    exact ⟨0, first, call, rfl, key, bump, 0, t, call2, rfl, key2, rfl⟩

/-- Composition with the actual current-policy parser; no configuration facts
are assumed by this forward implication. -/
theorem currentAt_ok_iff (s t : SvmState) (buf : Ptr) (multisig custody : AccountView)
    (keyA keyB keyC : Ptr) (index : UInt8) :
    validateCurrentSquadsAt buf multisig custody keyA keyB keyC index s = .ok () t ↔
    ∃ bumpOff, Squads.ConfigurationFacts s multisig keyA keyB keyC bumpOff ∧
      validateAddressesAt buf multisig custody index bumpOff s = .ok () t := by
  simp only [validateCurrentSquadsAt, bind_ok_iff, Squads.configuration_ok_iff]
  constructor
  · rintro ⟨off, middle, ⟨facts, rfl⟩, run⟩
    exact ⟨off, facts, run⟩
  · rintro ⟨off, facts, run⟩
    exact ⟨off, s, ⟨facts, rfl⟩, run⟩



theorem prepared_word_0 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 0) = 0x6823e247cec48106 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_8 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 8) = 0x09af87c85e55b1b8 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_16 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 16) = 0xf5a36cb6fb7efc2e := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_24 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 24) = 0xa8b79cacd468bf2f := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_32 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 32) = 0x67697369746c756d := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_40 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 40) = 0x000000746c756176 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_56 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 56) = buf + 32 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_64 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 64) = 8 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_72 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 72) = buf + 32 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_80 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 80) = 8 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_88 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 88) = AccountView.dataPtr multisig + 8 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..

theorem prepared_word_96 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (_bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readU64 (buf + 96) = 32 := by
  unfold prepared
  repeat first
    | rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | rw [readU64_writeU8_field_disj _ buf _ _ _ (by decide)
        (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    | exact SvmState.readU64_writeU64_same ..



private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

private theorem word_read (s : SvmState) (p : Ptr) : memReadU64 s.mem p = s.readU64 p := rfl

def namespaceBytes : List UInt8 := [109,117,108,116,105,115,105,103]
def vaultLabelBytes : List UInt8 := [118,97,117,108,116]
def programBytes : List UInt8 :=
  pubkeyToBytes ⟨0x6823e247cec48106, 0x09af87c85e55b1b8,
    0xf5a36cb6fb7efc2e, 0xa8b79cacd468bf2f⟩

theorem prepared_program (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readBytes buf 32 = programBytes := by
  rw [← bytes_read, memReadBytes_32_eq_pubkeyToBytes]
  unfold readPubkey programBytes
  have zero := prepared_word_0 s buf multisig index bound
  simp only [UInt64.add_zero] at zero
  rw [zero]
  rw [prepared_word_8 s buf multisig index bound, prepared_word_16 s buf multisig index bound,
    prepared_word_24 s buf multisig index bound]

private theorem bytes_take (s : SvmState) (p : Ptr) (n k : Nat) :
    (s.readBytes p (n + k)).take n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [SvmState.readBytes, List.take_succ_cons, ih]

theorem prepared_namespace (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readBytes (buf + 32) 8 = namespaceBytes := by
  rw [← bytes_read, memReadBytes_8_eq_u64ToLeBytes, word_read,
    prepared_word_32 s buf multisig index bound]
  rfl

theorem prepared_label (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readBytes (buf + 40) 5 = vaultLabelBytes := by
  rw [← bytes_take _ _ 5 3, ← bytes_read]
  change (memReadBytes (prepared s buf multisig index).mem (buf + 40) 8).take 5 = _
  rw [memReadBytes_8_eq_u64ToLeBytes, word_read, prepared_word_40 s buf multisig index bound]
  rfl

theorem prepared_index (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64) :
    (prepared s buf multisig index).readBytes (buf + 48) 1 = [index] := by
  change [(prepared s buf multisig index).readU8 (buf + 48)] = [index]
  unfold prepared
  repeat rw [readU8_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  rw [readU8_writeU8_same]

private theorem scratch64 (s : SvmState) (buf off value x : Ptr)
    (bound : buf.toNat + 160 < 2 ^ 64) (fits : off.toNat + 8 ≤ 160)
    (outside : ¬ inSpan buf 160 x) :
    (s.writeU64 (buf + off) value).mem x = s.mem x := by
  have offsetNat : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span _ _ _ _ (by rw [offsetNat]; omega)
  intro inside
  apply outside
  change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
  change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 160
  rw [offsetNat] at inside
  omega

private theorem scratch8 (s : SvmState) (buf off x : Ptr) (value : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (fits : off.toNat + 1 ≤ 160)
    (outside : ¬ inSpan buf 160 x) :
    (s.writeU8 (buf + off) value).mem x = s.mem x := by
  have offsetNat : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU8_ne
  intro equal
  subst x
  apply outside
  change buf.toNat ≤ (buf + off).toNat ∧ (buf + off).toNat < buf.toNat + 160
  rw [offsetNat]
  omega

theorem prepared_frame (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (x : Ptr) (bound : buf.toNat + 160 < 2 ^ 64)
    (outside : ¬ inSpan buf 160 x) :
    (prepared s buf multisig index).mem x = s.mem x := by
  unfold prepared
  repeat first
    | rw [scratch64 _ buf _ _ x bound (by decide) outside]
    | rw [scratch8 _ buf _ x _ bound (by decide) outside]

theorem custody_prepared_frame (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (x : Ptr) (bound : buf.toNat + 160 < 2 ^ 64)
    (outside : ¬ inSpan buf 160 x) :
    (custodyPrepared s buf multisig).mem x = s.mem x := by
  unfold custodyPrepared
  repeat rw [scratch64 _ buf _ _ x bound (by decide) outside]

theorem prepared_bytes_original (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (p : Ptr) (n : Nat) (bound : buf.toNat + 160 < 2 ^ 64)
    (readBound : p.toNat + n ≤ 2 ^ 64)
    (separate : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → ¬ inSpan buf 160 x) :
    (prepared s buf multisig index).readBytes p n = s.readBytes p n := by
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ readBound
  intro x lower upper
  exact prepared_frame s buf multisig index x bound (separate x lower upper)

theorem multisig_seed_bytes (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (bound : buf.toNat + 160 < 2 ^ 64)
    (sourceBound : (AccountView.dataPtr multisig + 8).toNat + 32 ≤ 2 ^ 64)
    (sourceSeparate : spansDisjoint buf 160 (AccountView.dataPtr multisig + 8) 32)
    (prefixNonzero : buf + 32 ≠ 0) (sourceNonzero : AccountView.dataPtr multisig + 8 ≠ 0) :
    decodeSignerSeedGroup (prepared s buf multisig index).mem (buf + 56) 3 =
      some (namespaceBytes ++ namespaceBytes ++ s.readBytes (AccountView.dataPtr multisig + 8) 32) := by
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd,
    prepared_word_56 s buf multisig index bound, prepared_word_64 s buf multisig index bound,
    prepared_word_72 s buf multisig index bound, prepared_word_80 s buf multisig index bound,
    prepared_word_88 s buf multisig index bound, prepared_word_96 s buf multisig index bound]
  have original := prepared_bytes_original s buf multisig index (AccountView.dataPtr multisig + 8) 32
    bound sourceBound (fun _ lo hi => not_inSpan_of_spansDisjoint sourceSeparate ⟨lo, hi⟩)
  simp [MAX_PDA_SEED_LEN, prefixNonzero, sourceNonzero, bytes_read, prepared_namespace s buf multisig index bound,
    original, List.append_assoc]

end VaultV1.Proofs.SquadsAddresses
