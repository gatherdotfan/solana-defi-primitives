import VaultV1.Proofs.CreateFrame

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Actual PDA result followed by the initializer's two bump-descriptor stores. -/
def signingState (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) : SvmState :=
  signedSeedState (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes
    (buf + 56) digest) buf

private theorem offsetNat (buf off : Ptr) (bound : buf.toNat + 264 < 2 ^ 64)
    (fits : off.toNat ≤ 264) : (buf + off).toNat = buf.toNat + off.toNat :=
  u64_add_toNat_noWrap (by omega)

/-- All bytes in the original two-descriptor image survive the actual PDA output
and added bump descriptor. -/
theorem signing_prefix (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) (x : Ptr)
    (lo : buf.toNat ≤ x.toNat) (hi : x.toNat < buf.toNat + 40) :
    (signingState buf s recipient digest bump).mem x = (seedState buf s recipient).mem x := by
  have n40 := offsetNat buf 40 bound (by decide)
  have n48 := offsetNat buf 48 bound (by decide)
  have n56 := offsetNat buf 56 bound (by decide)
  have n88 := offsetNat buf 88 bound (by decide)
  simp only [UInt64.reduceToNat] at n40 n48 n56 n88
  unfold signingState signedSeedState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [mem_writeU64_outside_span _ (buf + 48) x 1 (by rw [n48]; omega)
    (by change ¬ ((buf + 48).toNat ≤ x.toNat ∧ x.toNat < (buf + 48).toNat + 8); rw [n48]; omega),
    mem_writeU64_outside_span _ (buf + 40) x (buf + 88) (by rw [n40]; omega)
    (by change ¬ ((buf + 40).toNat ≤ x.toNat ∧ x.toNat < (buf + 40).toNat + 8); rw [n40]; omega),
    SvmState.writeBytes_mem_outside _ (buf + 56) digest x
      (by rw [n56, length]; omega) (by rw [n56, length]; omega),
    mem_writeU8_ne _ (buf + 88) x bump (by intro eq; subst x; omega)]

/-- Exact six words read by the three-seed CPI signer decoder. -/
theorem signing_descriptors (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) :
    let u := signingState buf s recipient digest bump
    u.readU64 (buf + 8) = buf ∧ u.readU64 (buf + 16) = 8 ∧
    u.readU64 (buf + 24) = AccountView.keyPtr recipient ∧ u.readU64 (buf + 32) = 32 ∧
    u.readU64 (buf + 40) = buf + 88 ∧ u.readU64 (buf + 48) = 1 := by
  have same (off : Ptr) (fits : off.toNat + 8 ≤ 40) :
      (signingState buf s recipient digest bump).readU64 (buf + off) =
        (seedState buf s recipient).readU64 (buf + off) := by
    have natOff := offsetNat buf off bound (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
    rw [natOff] at inside
    exact signing_prefix buf s recipient digest bump length bound x (by omega) (by omega)
  obtain ⟨p0, l0, p1, l1⟩ := seed_descriptors buf s recipient (by omega)
  refine ⟨(same 8 (by decide)).trans p0, (same 16 (by decide)).trans l0,
    (same 24 (by decide)).trans p1, (same 32 (by decide)).trans l1, ?_, ?_⟩
  · unfold signingState signedSeedState
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [readU64_writeU64_field_disj _ buf 40 48 1 (by decide)
      (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    exact SvmState.readU64_writeU64_same ..
  · unfold signingState signedSeedState
    simp only [UInt64.add_assoc, UInt64.reduceAdd, SvmState.readU64_writeU64_same]

private theorem word_read (s : SvmState) (p : Ptr) : memReadU64 s.mem p = s.readU64 p := rfl
private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

theorem signing_namespace (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) :
    (signingState buf s recipient digest bump).readBytes buf 8 = namespaceBytes := by
  have same : (signingState buf s recipient digest bump).readBytes buf 8 =
      (seedState buf s recipient).readBytes buf 8 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega)
    intro x lo hi
    exact signing_prefix buf s recipient digest bump length bound x lo (by omega)
  exact same.trans (seed_namespace buf s recipient)

theorem signing_recipient (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32) :
    (signingState buf s recipient digest bump).readBytes (AccountView.keyPtr recipient) 32 =
      s.readBytes (AccountView.keyPtr recipient) 32 := by
  have same : (signingState buf s recipient digest bump).readBytes (AccountView.keyPtr recipient) 32 =
      (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest).readBytes
        (AccountView.keyPtr recipient) 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
    intro x lo hi
    exact signed_seed_frame _ buf x bound (not_inSpan_of_spansDisjoint separate ⟨lo, hi⟩)
  exact same.trans (pda_result_preserves_bytes buf s recipient digest bump
    (AccountView.keyPtr recipient) length bound keyBound separate)

theorem signing_bump (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) :
    (signingState buf s recipient digest bump).readU8 (buf + 88) = bump := by
  unfold signingState signedSeedState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [readU8_writeU64_field_disj _ buf 88 48 1 (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega),
    readU8_writeU64_field_disj _ buf 88 40 (buf + 88) (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  have n56 := offsetNat buf 56 bound (by decide)
  have n88 := offsetNat buf 88 bound (by decide)
  simp only [UInt64.reduceToNat] at n56 n88
  change (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest).mem
      (buf + 88) = bump
  rw [SvmState.writeBytes_mem_outside _ (buf + 56) digest (buf + 88)
    (by rw [n56, length]; omega) (by rw [n56, n88, length]; omega)]
  simp [SvmState.writeU8]

/-- The signer receives the exact fixed namespace, original recipient and
canonical bump as three seeds; no instruction-controlled seed is accepted. -/
theorem signing_bytes (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32)
    (nonzero : buf ≠ 0) (keyNonzero : AccountView.keyPtr recipient ≠ 0) :
    decodeSignerSeedGroup (signingState buf s recipient digest bump).mem (buf + 8) 3 =
      some (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32 ++ [bump]) := by
  obtain ⟨p0, l0, p1, l1, p2, l2⟩ := signing_descriptors buf s recipient digest bump length bound
  have bumpNonzero : buf + 88 ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [offsetNat buf 88 bound (by decide)] at natEq
    change buf.toNat + 88 = 0 at natEq
    omega
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd,
    p0, l0, p1, l1, p2, l2]
  have bumpBytes : (signingState buf s recipient digest bump).readBytes (buf + 88) 1 = [bump] := by
    change [(signingState buf s recipient digest bump).readU8 (buf + 88)] = [bump]
    rw [signing_bump buf s recipient digest bump length bound]
  simp [MAX_PDA_SEED_LEN, nonzero, keyNonzero, bumpNonzero, bytes_read,
    signing_namespace buf s recipient digest bump length bound,
    signing_recipient buf s recipient digest bump length bound keyBound separate,
    bumpBytes, List.append_assoc]


private theorem high64 (s : SvmState) (buffer off value x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 8 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU64 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span _ _ _ _ (by rw [offset]; omega)
  change ¬ ((buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8)
  rw [offset]
  omega

private theorem high32 (s : SvmState) (buffer off x : Ptr) (value : UInt32)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 4 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU32 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU32_outside _ _ _ _ (by rw [offset]; omega)
  change ¬ ((buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 4)
  rw [offset]
  omega

private theorem high8 (s : SvmState) (buffer off x : Ptr) (value : UInt8)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 1 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU8 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU8_ne
  intro eq
  subst x
  omega

theorem allocation_signer_frame (s : SvmState) (system vault seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (high : buffer.toNat + 148 ≤ x.toNat) :
    (allocationState s system vault seeds buffer).mem x = (signerState s buffer seeds).mem x := by
  unfold allocationState instructionState infoState metaState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first
    | rw [high64 _ buffer _ _ x bound (by decide) high]
    | rw [high32 _ buffer _ x _ bound (by decide) high]
    | rw [high8 _ buffer _ x _ bound (by decide) high]

/-- The actual allocation adapter's one signer group points at the initializer's
three descriptors. Header/meta/account-info marshalling cannot replace it. -/
theorem allocation_signer_group (s : SvmState) (system vault seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := allocationState s system vault seeds buffer
    u.readU64 (buffer + 152) = seeds ∧ u.readU64 (buffer + 160) = 3 := by
  have same (off : Ptr) (lo : 148 ≤ off.toNat) (hi : off.toNat + 8 ≤ 168) :
      (allocationState s system vault seeds buffer).readU64 (buffer + off) =
        (signerState s buffer seeds).readU64 (buffer + off) := by
    have natOff : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8 at inside
    rw [natOff] at inside
    exact allocation_signer_frame s system vault seeds buffer x bound (by omega)
  dsimp only
  rw [same 152 (by decide) (by decide), same 160 (by decide) (by decide)]
  unfold signerState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, SvmState.readU64_writeU64_same ..⟩
  rw [readU64_writeU64_field_disj _ buffer 152 160 3 (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

/-- Allocation marshalling preserves the exact three seed descriptors and all
referenced bytes. This is the actual buffer layout passed to invoke_signed. -/
theorem allocation_seed_bytes (buf : Ptr) (s : SvmState) (recipient system vault : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32)
    (nonzero : buf ≠ 0) (keyNonzero : AccountView.keyPtr recipient ≠ 0) :
    let u := allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96)
    decodeSignerSeedGroup u.mem (buf + 8) 3 =
      some (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32 ++ [bump]) := by
  let v := signingState buf s recipient digest bump
  let u := allocationState v system vault (buf + 8) (buf + 96)
  have n96 := offsetNat buf 96 bound (by decide)
  simp only [UInt64.reduceToNat] at n96
  have subBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have frame := allocation_scratch_frame v system vault (buf + 8) (buf + 96)
  have insideBytes (off : Ptr) (n : Nat) (fits : off.toNat + n ≤ 96) :
      u.readBytes (buf + off) n = v.readBytes (buf + off) n := by
    have natOff := offsetNat buf off bound (by omega)
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by rw [natOff]; omega)
    intro x lo hi
    apply frame x subBound
    change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]
    rw [natOff] at lo hi
    omega
  have words (off : Ptr) (fits : off.toNat + 8 ≤ 56) :
      u.readU64 (buf + off) = v.readU64 (buf + off) := by
    have natOff := offsetNat buf off bound (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    apply frame x subBound
    change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
    rw [natOff] at inside
    change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]
    omega
  have originalRecipient : u.readBytes (AccountView.keyPtr recipient) 32 =
      s.readBytes (AccountView.keyPtr recipient) 32 := by
    have same : u.readBytes (AccountView.keyPtr recipient) 32 = v.readBytes (AccountView.keyPtr recipient) 32 := by
      apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
      intro x lo hi
      apply frame x subBound
      have outside := not_inSpan_of_spansDisjoint separate ⟨lo, hi⟩
      change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 264) at outside
      change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
      rw [n96]
      omega
    exact same.trans (signing_recipient buf s recipient digest bump length bound keyBound separate)
  have fixedLabel : u.readBytes buf 8 = namespaceBytes := by
    have same := insideBytes 0 8 (by decide)
    simp only [UInt64.add_zero] at same
    exact same.trans (signing_namespace buf s recipient digest bump length bound)
  have bumpBytes : u.readBytes (buf + 88) 1 = [bump] := by
    rw [insideBytes 88 1 (by decide)]
    change [v.readU8 (buf + 88)] = [bump]
    rw [signing_bump buf s recipient digest bump length bound]
  have bumpNonzero : buf + 88 ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [offsetNat buf 88 bound (by decide)] at natEq
    change buf.toNat + 88 = 0 at natEq
    omega
  obtain ⟨p0, l0, p1, l1, p2, l2⟩ := signing_descriptors buf s recipient digest bump length bound
  change v.readU64 (buf + 8) = buf at p0
  change v.readU64 (buf + 16) = 8 at l0
  change v.readU64 (buf + 24) = AccountView.keyPtr recipient at p1
  change v.readU64 (buf + 32) = 32 at l1
  change v.readU64 (buf + 40) = buf + 88 at p2
  change v.readU64 (buf + 48) = 1 at l2
  change decodeSignerSeedGroup u.mem (buf + 8) 3 = _
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd,
    words 8 (by decide), words 16 (by decide), words 24 (by decide), words 32 (by decide),
    words 40 (by decide), words 48 (by decide), p0, l0, p1, l1, p2, l2]
  simp [MAX_PDA_SEED_LEN, nonzero, keyNonzero, bumpNonzero, bytes_read,
    fixedLabel, originalRecipient, bumpBytes, List.append_assoc]

/-- The allocator's scratch cannot change any original external account key. -/
theorem allocation_original_bytes (buf : Ptr) (s : SvmState) (recipient system vault : AccountView)
    (digest : List UInt8) (bump : UInt8) (p : Ptr) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) (keyBound : p.toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buf 264 p 32) :
    let u := allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96)
    u.readBytes p 32 = s.readBytes p 32 := by
  have n96 := offsetNat buf 96 bound (by decide)
  simp only [UInt64.reduceToNat] at n96
  have subBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have original := pda_result_preserves_bytes buf s recipient digest bump p length bound keyBound separate
  have same :
      (allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96)).readBytes p 32 =
        (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest).readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
    intro x lo hi
    have outside := not_inSpan_of_spansDisjoint separate ⟨lo, hi⟩
    have small : ¬ inSpan (buf + 96) 168 x := by
      change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 264) at outside
      change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
      rw [n96]
      omega
    rw [allocation_scratch_frame _ system vault (buf + 8) (buf + 96) x subBound small]
    exact signed_seed_frame _ buf x bound outside
  exact same.trans original

private theorem pda_signer_of_decoded {mem : Ptr → UInt8} {progId : List UInt8}
    {keyPtr group seeds : Ptr} {bytes : List UInt8}
    (groupNonzero : group ≠ 0) (seedsNonzero : seeds ≠ 0) (programLength : progId.length = 32)
    (pointer : memReadU64 mem group = seeds) (count : memReadU64 mem (group + 8) = 3)
    (decoded : decodeSignerSeedGroup mem seeds 3 = some bytes)
    (digest : Sha256.hash (bytes ++ progId ++ pdaMarkerBytes) = memReadBytes mem keyPtr 32)
    (offcurve : Ed25519.isOffCurveBytes (Sha256.hash (bytes ++ progId ++ pdaMarkerBytes)) = true) :
    cpiSignedBySeeds mem progId keyPtr group 1 = true := by
  unfold cpiSignedBySeeds
  simp only [show ((1 : UInt64) == 0) = false from rfl,
    show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false from rfl,
    beq_eq_false_iff_ne.mpr groupNonzero, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change cpiSignedBySeedsLoop mem progId keyPtr group (0 + 1) = true
  unfold cpiSignedBySeedsLoop
  dsimp only
  rw [pointer, count]
  simp only [MAX_PDA_SEEDS, programLength, show decide ((3 : UInt64) > 16) = false from rfl,
    show ((3 : UInt64) != 0) = true from rfl, beq_eq_false_iff_ne.mpr seedsNonzero,
    Bool.true_and, Bool.false_or, show (32 != 32) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl, decoded]
  rw [show cpiSignedBySeedsLoop mem progId keyPtr (group + 16) 0 = false from rfl, Bool.or_false]
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr digest, offcurve⟩

private theorem bytes_caller (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    (s.writeBytes p bytes).callerProgramId = s.callerProgramId := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 p b) (p + 1)

private theorem allocation_caller (s : SvmState) (system vault seeds buffer : Ptr) :
    (allocationState s system vault seeds buffer).callerProgramId = s.callerProgramId := rfl

private theorem signing_caller (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) :
    (signingState buf s recipient digest bump).callerProgramId = s.callerProgramId := by
  unfold signingState signedSeedState
  change (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest).callerProgramId = _
  rw [bytes_caller]
  rfl

/-- Canonical input PDA data constructively authorizes the real Allocate CPI.
This proves the SHA-256/off-curve signer check from original input bytes and
actual marshalling, rather than assuming signer authorization or CPI success. -/
theorem allocation_canonical_signer (buf : Ptr) (s : SvmState) (recipient system vault : AccountView)
    (bump : UInt8) (bound : buf.toNat + 264 < 2 ^ 64)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (recipientSeparate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32)
    (vaultBound : (AccountView.keyPtr vault).toNat + 32 ≤ 2 ^ 64)
    (vaultSeparate : spansDisjoint buf 264 (AccountView.keyPtr vault) 32)
    (nonzero : buf ≠ 0) (recipientNonzero : AccountView.keyPtr recipient ≠ 0)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump)) :
    let u := allocationState (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump)
      system vault (buf + 8) (buf + 96)
    cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr vault) (buf + 96 + 152) 1 = true := by
  let digest := s.readBytes (AccountView.keyPtr vault) 32
  let v := signingState buf s recipient digest bump
  let u := allocationState v system vault (buf + 8) (buf + 96)
  obtain ⟨_, _, hashed, length, offcurve, _⟩ := tryFindPda_some_spec _ _ canonical
  have n96 := offsetNat buf 96 bound (by decide)
  simp only [UInt64.reduceToNat] at n96
  have subBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have metadata : u.callerProgramId = s.callerProgramId :=
    (allocation_caller v system vault (buf + 8) (buf + 96)).trans (signing_caller buf s recipient digest bump)
  have nonzeroOffset (off : Ptr) (positive : 0 < off.toNat) (fit : off.toNat ≤ 264) : buf + off ≠ 0 := by
    intro eq
    have neq := congrArg UInt64.toNat eq
    rw [offsetNat buf off bound fit] at neq
    change buf.toNat + off.toNat = 0 at neq
    omega
  have groupNonzero : buf + 96 + 152 ≠ 0 := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd] using nonzeroOffset 248 (by decide) (by decide)
  obtain ⟨pointer, count⟩ := allocation_signer_group v system vault (buf + 8) (buf + 96) subBound
  have decoded := allocation_seed_bytes buf s recipient system vault digest bump length bound
    recipientBound recipientSeparate nonzero recipientNonzero
  have original := allocation_original_bytes buf s recipient system vault digest bump
    (AccountView.keyPtr vault) length bound vaultBound vaultSeparate
  change cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr vault) (buf + 96 + 152) 1 = true
  rw [metadata]
  apply pda_signer_of_decoded groupNonzero (nonzeroOffset 8 (by decide) (by decide)) programLength
  · rw [word_read]
    exact pointer
  · rw [word_read]
    simpa only [UInt64.add_assoc, UInt64.reduceAdd] using count
  · exact decoded
  · rw [bytes_read, original]
    exact hashed.symm
  · rw [← hashed]
    exact offcurve

end VaultV1.Proofs.Create
