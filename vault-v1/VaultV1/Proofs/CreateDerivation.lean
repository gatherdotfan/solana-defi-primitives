import VaultV1.Proofs.CreateInitialization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

def namespaceBytes : List UInt8 := [118, 97, 117, 108, 116, 45, 118, 49]

theorem seed_namespace (buf : Ptr) (s : SvmState) (recipient : AccountView) :
    (seedState buf s recipient).readBytes (buf) 8 = namespaceBytes := by
  simp [seedState, namespaceBytes, SvmState.readBytes, SvmState.readU8, SvmState.writeU64,
    SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc]


theorem seed_descriptors (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (bound : (buf).toNat + 40 < 2 ^ 64) :
    let b := buf
    let u := seedState buf s recipient
    u.readU64 (b + 8) = b ∧ u.readU64 (b + 16) = 8 ∧
    u.readU64 (b + 24) = AccountView.keyPtr recipient ∧ u.readU64 (b + 32) = 32 := by
  let b := buf
  change b.toNat + 40 < 2 ^ 64 at bound
  unfold seedState
  dsimp only
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    repeat rw [readU64_writeU64_field_disj _ b _ _ _ (by decide)
      (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    exact SvmState.readU64_writeU64_same ..

theorem seed_frame (buf : Ptr) (s : SvmState) (recipient : AccountView) (x : Ptr)
    (bound : (buf).toNat + 40 < 2 ^ 64)
    (outside : ¬ inSpan (buf) 40 x) :
    (seedState buf s recipient).mem x = s.mem x := by
  let b := buf
  change b.toNat + 40 < 2 ^ 64 at bound
  change ¬ inSpan b 40 x at outside
  have keep (u : SvmState) (off value : UInt64) (fits : off.toNat + 8 ≤ 40) :
      (u.writeU64 (b + off) value).mem x = u.mem x := by
    have natOff : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply mem_writeU64_outside_span _ _ _ _ (by rw [natOff]; omega)
    intro inside
    apply outside
    change (b + off).toNat ≤ x.toNat ∧ x.toNat < (b + off).toNat + 8 at inside
    change b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40
    rw [natOff] at inside
    omega
  unfold seedState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat rw [keep _ _ _ (by decide)]


theorem seed_read_original (buf : Ptr) (s : SvmState) (recipient : AccountView) (p : Ptr)
    (bound : (buf).toNat + 40 < 2 ^ 64)
    (keyBound : p.toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint (buf) 40 p 32) :
    (seedState buf s recipient).readBytes p 32 = s.readBytes p 32 := by
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
  intro x lower upper
  exact seed_frame buf s recipient x bound (not_inSpan_of_spansDisjoint separate ⟨lower, upper⟩)

private theorem word_read (s : SvmState) (p : Ptr) : memReadU64 s.mem p = s.readU64 p := rfl
private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

theorem seed_bytes (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (bound : (buf).toNat + 40 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint (buf) 40 (AccountView.keyPtr recipient) 32)
    (bufferNonzero : buf ≠ 0) (keyNonzero : AccountView.keyPtr recipient ≠ 0) :
    decodeSignerSeedGroup (seedState buf s recipient).mem (buf + 8) 2 =
      some (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32) := by
  obtain ⟨p0, len0, p1, len1⟩ := seed_descriptors buf s recipient bound
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd,
    p0, len0, p1, len1]
  simp [MAX_PDA_SEED_LEN, bufferNonzero, keyNonzero, bytes_read, seed_namespace,
    seed_read_original buf s recipient (AccountView.keyPtr recipient) bound keyBound separate]


private theorem small_seed_separation {buffer p : Ptr}
    (sep : spansDisjoint buffer 264 p 32) : spansDisjoint buffer 40 p 32 := by
  change buffer.toNat + 264 ≤ p.toNat ∨ p.toNat + 32 ≤ buffer.toNat at sep
  change buffer.toNat + 40 ≤ p.toNat ∨ p.toNat + 32 ≤ buffer.toNat
  omega

theorem pda_result_preserves_bytes (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (p : Ptr)
    (length : digest.length = 32)
    (bound : (buf).toNat + 264 < 2 ^ 64)
    (keyBound : p.toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint (buf) 264 p 32) :
    (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes
      (buf + 56) digest).readBytes p 32 = s.readBytes p 32 := by
  let b := buf
  change b.toNat + 264 < 2 ^ 64 at bound
  have addrNat : (b + 56).toNat = b.toNat + 56 :=
    u64_add_toNat_noWrap (by change b.toNat + 56 < 2 ^ 64; omega)
  have bumpNat : (b + 88).toNat = b.toNat + 88 :=
    u64_add_toNat_noWrap (by change b.toNat + 88 < 2 ^ 64; omega)
  apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ keyBound
  intro x lower upper
  have outside : ¬ inSpan b 264 x := not_inSpan_of_spansDisjoint separate ⟨lower, upper⟩
  change ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 264) at outside
  rw [SvmState.writeBytes_mem_outside _ (b + 56) digest x
    (by rw [length, addrNat]; omega) (by rw [length, addrNat]; omega),
    mem_writeU8_ne _ (b + 88) x bump (by intro eq; subst x; rw [bumpNat] at outside; omega)]
  exact seed_frame buf s recipient x (by change b.toNat + 40 < 2 ^ 64; omega)
    (by change ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40); omega)

/-- Actual initializer success binds the original vault-key bytes to the unique
canonical search over `vault-v1`, the original recipient-key bytes and original
program-ID bytes. Here original means the initializer's entry state;
CreateComposition.create_canonical_binding lifts this through the preceding validation. -/
theorem initialize_canonical_binding {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (bound : (buf).toNat + 264 < 2 ^ 64)
    (bufferNonzero : buf ≠ 0)
    (recipientNonzero : AccountView.keyPtr recipient ≠ 0)
    (sources : ∀ p, p = AccountView.keyPtr vault ∨ p = AccountView.keyPtr recipient ∨ p = programId →
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (buf) 264 p 32)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    ∃ bump, tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      (s.readBytes programId 32) = some (s.readBytes (AccountView.keyPtr vault) 32, bump) := by
  obtain ⟨pdaState, _, _, pdaRun, matched, _⟩ := (initialize_ok_iff ..).mp run
  obtain ⟨bytes, digest, bump, decoded, found, result⟩ := pda_success_witness pdaRun
  have v := sources (AccountView.keyPtr vault) (Or.inl rfl)
  have r := sources (AccountView.keyPtr recipient) (Or.inr (Or.inl rfl))
  have p := sources programId (Or.inr (Or.inr rfl))
  have seedBound : (buf).toNat + 40 < 2 ^ 64 := by omega
  simp only [UInt64.reduceToNat] at decoded
  rw [seed_bytes buf s recipient seedBound r.1 (small_seed_separation r.2) bufferNonzero recipientNonzero] at decoded
  have bytesEq := Option.some.inj decoded
  rw [← bytesEq, seed_read_original buf s recipient programId seedBound p.1 (small_seed_separation p.2)] at found
  obtain ⟨_, _, _, length, _, _⟩ := tryFindPda_some_spec _ _ found
  have original := pda_result_preserves_bytes buf s recipient digest bump (AccountView.keyPtr vault) length bound v.1 v.2
  rw [← result] at original
  have matchedBytes : pdaState.readBytes (AccountView.keyPtr vault) 32 =
      pdaState.readBytes (buf + 56) 32 := by
    rw [← bytes_read, ← bytes_read, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, matched]
  have addrNat : (buf + 56).toNat = (buf).toNat + 56 :=
    u64_add_toNat_noWrap (by change (buf).toNat + 56 < 2 ^ 64; omega)
  have output : pdaState.readBytes (buf + 56) 32 = digest := by
    rw [result]
    have out := SvmState.readBytes_writeBytes_same
      ((seedState buf s recipient).writeU8 (buf + 88) bump)
      (buf + 56) digest (by rw [length, addrNat]; omega)
    simpa only [length] using out
  have originalDigest : s.readBytes (AccountView.keyPtr vault) 32 = digest := original.symm.trans (matchedBytes.trans output)
  exact ⟨bump, by simpa only [originalDigest] using found⟩

end VaultV1.Proofs.Create
