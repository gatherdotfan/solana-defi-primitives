import VaultV1.Proofs.SquadsAddressPreparation

open LeanSVM LeanSVM.Verify VaultV1.Squads
namespace VaultV1.Proofs.SquadsAddresses

private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

private theorem word_read (s : SvmState) (p : Ptr) : memReadU64 s.mem p = s.readU64 p := rfl

def pdaOutput (s : SvmState) (buf : Ptr) (digest : List UInt8) (bump : UInt8) : SvmState :=
  (s.writeU8 (buf + 49) bump).writeBytes (buf + 120) digest

theorem pda_output_frame (s : SvmState) (buf : Ptr) (digest : List UInt8) (bump : UInt8)
    (x : Ptr) (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (outside : x.toNat < buf.toNat + 120 ∨ buf.toNat + 152 ≤ x.toNat)
    (notBump : x ≠ buf + 49) :
    (pdaOutput s buf digest bump).mem x = s.mem x := by
  have addressNat : (buf + 120).toNat = buf.toNat + 120 :=
    u64_add_toNat_noWrap (by change buf.toNat + 120 < 2 ^ 64; omega)
  unfold pdaOutput
  rw [SvmState.writeBytes_mem_outside _ _ _ _ (by rw [length, addressNat]; omega)
    (by rw [length, addressNat]; exact outside)]
  exact mem_writeU8_ne _ _ _ _ notBump

theorem pda_output_reads (s : SvmState) (buf off : Ptr) (n : Nat)
    (digest : List UInt8) (bump : UInt8) (bound : buf.toNat + 160 < 2 ^ 64)
    (length : digest.length = 32) (fits : off.toNat + n ≤ 120)
    (skipBump : off.toNat + n ≤ 49 ∨ 50 ≤ off.toNat) :
    (pdaOutput s buf digest bump).readBytes (buf + off) n = s.readBytes (buf + off) n := by
  have offNat : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have bumpNat : (buf + 49).toNat = buf.toNat + 49 :=
    u64_add_toNat_noWrap (by change buf.toNat + 49 < 2 ^ 64; omega)
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by rw [offNat]; omega)
  intro x lo hi
  apply pda_output_frame _ _ _ _ _ bound length (Or.inl (by rw [offNat] at hi; omega))
  intro eq
  subst x
  rw [bumpNat, offNat] at lo hi
  omega

theorem pda_output_word (s : SvmState) (buf off : Ptr)
    (digest : List UInt8) (bump : UInt8) (bound : buf.toNat + 160 < 2 ^ 64)
    (length : digest.length = 32) (fits : off.toNat + 8 ≤ 120)
    (skipBump : off.toNat + 8 ≤ 49 ∨ 50 ≤ off.toNat) :
    (pdaOutput s buf digest bump).readU64 (buf + off) = s.readU64 (buf + off) := by
  have offNat : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have bumpNat : (buf + 49).toNat = buf.toNat + 49 :=
    u64_add_toNat_noWrap (by change buf.toNat + 49 < 2 ^ 64; omega)
  apply readU64_eq_of_memEqRange (by rw [offNat]; omega)
  intro x inside
  change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
  rw [offNat] at inside
  apply pda_output_frame _ _ _ _ _ bound length (Or.inl (by omega))
  intro eq
  subst x
  rw [bumpNat] at inside
  omega

theorem custody_prepared_low_reads (s : SvmState) (buf off : Ptr) (n : Nat)
    (multisig : AccountView) (bound : buf.toNat + 160 < 2 ^ 64)
    (fits : off.toNat + n ≤ 72) :
    (custodyPrepared s buf multisig).readBytes (buf + off) n = s.readBytes (buf + off) n := by
  have offNat : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by rw [offNat]; omega)
  intro x lo hi
  rw [offNat] at lo hi
  have keep (u : SvmState) (w value : UInt64) (wlo : 72 ≤ w.toNat) (whi : w.toNat + 8 ≤ 120) :
      (u.writeU64 (buf + w) value).mem x = u.mem x := by
    have natW : (buf + w).toNat = buf.toNat + w.toNat := u64_add_toNat_noWrap (by omega)
    apply mem_writeU64_outside_span _ _ _ _ (by rw [natW]; omega)
    change ¬ ((buf + w).toNat ≤ x.toNat ∧ x.toNat < (buf + w).toNat + 8)
    rw [natW]
    omega
  unfold custodyPrepared
  repeat rw [keep _ _ _ (by decide) (by decide)]

theorem custody_word_72 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 72) = AccountView.keyPtr multisig := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_80 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 80) = 32 := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_88 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 88) = buf + 40 := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_96 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 96) = 5 := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_104 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 104) = buf + 48 := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_112 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (_bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 112) = 1 := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

theorem custody_word_56 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 56) = s.readU64 (buf + 56) := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]

theorem custody_word_64 (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (bound : buf.toNat + 160 < 2 ^ 64) :
    (custodyPrepared s buf multisig).readU64 (buf + 64) = s.readU64 (buf + 64) := by
  unfold custodyPrepared
  repeat rw [readU64_writeU64_field_disj _ buf _ _ _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]



theorem pda_output_scratch_frame (s : SvmState) (buf : Ptr) (digest : List UInt8)
    (bump : UInt8) (x : Ptr) (bound : buf.toNat + 160 < 2 ^ 64)
    (length : digest.length = 32) (outside : ¬ inSpan buf 160 x) :
    (pdaOutput s buf digest bump).mem x = s.mem x := by
  change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 160) at outside
  apply pda_output_frame _ _ _ _ _ bound length (by omega)
  intro eq
  subst x
  have bumpNat : (buf + 49).toNat = buf.toNat + 49 :=
    u64_add_toNat_noWrap (by change buf.toNat + 49 < 2 ^ 64; omega)
  rw [bumpNat] at outside
  omega

def secondInput (s : SvmState) (buf : Ptr) (multisig : AccountView) (index : UInt8)
    (digest : List UInt8) (bump : UInt8) : SvmState :=
  custodyPrepared (pdaOutput (prepared s buf multisig index) buf digest bump) buf multisig

theorem second_input_frame (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (digest : List UInt8) (bump : UInt8) (x : Ptr)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (outside : ¬ inSpan buf 160 x) :
    (secondInput s buf multisig index digest bump).mem x = s.mem x := by
  unfold secondInput
  rw [custody_prepared_frame _ _ _ _ bound outside,
    pda_output_scratch_frame _ _ _ _ _ bound length outside,
    prepared_frame _ _ _ _ _ bound outside]

theorem second_input_original (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (digest : List UInt8) (bump : UInt8) (p : Ptr)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (keyBound : p.toNat + 32 ≤ 2 ^ 64) (separate : spansDisjoint buf 160 p 32) :
    (secondInput s buf multisig index digest bump).readBytes p 32 = s.readBytes p 32 := by
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
  intro x lo hi
  exact second_input_frame _ _ _ _ _ _ _ bound length
    (not_inSpan_of_spansDisjoint separate ⟨lo, hi⟩)

theorem second_input_low (s : SvmState) (buf off : Ptr) (n : Nat)
    (multisig : AccountView) (index : UInt8) (digest : List UInt8) (bump : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (fits : off.toNat + n ≤ 49) :
    (secondInput s buf multisig index digest bump).readBytes (buf + off) n =
      (prepared s buf multisig index).readBytes (buf + off) n := by
  unfold secondInput
  rw [custody_prepared_low_reads _ _ _ _ _ bound (by omega),
    pda_output_reads _ _ _ _ _ _ bound length (by omega) (Or.inl fits)]

theorem second_input_program (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (digest : List UInt8) (bump : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32) :
    (secondInput s buf multisig index digest bump).readBytes buf 32 = programBytes := by
  have low := second_input_low s buf 0 32 multisig index digest bump bound length (by decide)
  simpa only [UInt64.add_zero, prepared_program s buf multisig index bound] using low

theorem custody_seed_bytes (s : SvmState) (buf : Ptr) (multisig : AccountView)
    (index : UInt8) (digest : List UInt8) (bump : UInt8)
    (bound : buf.toNat + 160 < 2 ^ 64) (length : digest.length = 32)
    (keyBound : (AccountView.keyPtr multisig).toNat + 32 ≤ 2 ^ 64)
    (keySeparate : spansDisjoint buf 160 (AccountView.keyPtr multisig) 32)
    (prefixNonzero : buf + 32 ≠ 0) (labelNonzero : buf + 40 ≠ 0)
    (indexNonzero : buf + 48 ≠ 0) (keyNonzero : AccountView.keyPtr multisig ≠ 0) :
    decodeSignerSeedGroup (secondInput s buf multisig index digest bump).mem (buf + 56) 4 =
      some (namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++
        vaultLabelBytes ++ [index]) := by
  have p0 : (secondInput s buf multisig index digest bump).readU64 (buf + 56) = buf + 32 := by
    unfold secondInput
    rw [custody_word_56 _ _ _ bound, pda_output_word _ _ _ _ _ bound length (by decide) (by decide),
      prepared_word_56 s buf multisig index bound]
  have len0 : (secondInput s buf multisig index digest bump).readU64 (buf + 64) = 8 := by
    unfold secondInput
    rw [custody_word_64 _ _ _ bound, pda_output_word _ _ _ _ _ bound length (by decide) (by decide),
      prepared_word_64 s buf multisig index bound]
  have ns := second_input_low s buf 32 8 multisig index digest bump bound length (by decide)
  rw [prepared_namespace s buf multisig index bound] at ns
  have label := second_input_low s buf 40 5 multisig index digest bump bound length (by decide)
  rw [prepared_label s buf multisig index bound] at label
  have ix := second_input_low s buf 48 1 multisig index digest bump bound length (by decide)
  rw [prepared_index s buf multisig index bound] at ix
  have key := second_input_original s buf multisig index digest bump (AccountView.keyPtr multisig)
    bound length keyBound keySeparate
  have q72 : (secondInput s buf multisig index digest bump).readU64 (buf + 72) = AccountView.keyPtr multisig :=
    custody_word_72 _ _ _ bound
  have q80 : (secondInput s buf multisig index digest bump).readU64 (buf + 80) = 32 :=
    custody_word_80 _ _ _ bound
  have q88 : (secondInput s buf multisig index digest bump).readU64 (buf + 88) = buf + 40 :=
    custody_word_88 _ _ _ bound
  have q96 : (secondInput s buf multisig index digest bump).readU64 (buf + 96) = 5 :=
    custody_word_96 _ _ _ bound
  have q104 : (secondInput s buf multisig index digest bump).readU64 (buf + 104) = buf + 48 :=
    custody_word_104 _ _ _ bound
  have q112 : (secondInput s buf multisig index digest bump).readU64 (buf + 112) = 1 :=
    custody_word_112 _ _ _ bound
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd, p0, len0,
    q72, q80, q88, q96, q104, q112]
  simp [MAX_PDA_SEED_LEN, prefixNonzero, labelNonzero, indexNonzero, keyNonzero,
    bytes_read, ns, label, ix, key, List.append_assoc]

end VaultV1.Proofs.SquadsAddresses
