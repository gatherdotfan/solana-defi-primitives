import VaultV1.Proofs.CreateMarshalling

open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify

namespace VaultV1.Proofs.Create

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩
    cases u
    exact h
  · intro h
    exact ⟨(), h⟩

/-- Fixed `vault-v1`/recipient descriptors in the caller-supplied 264-byte workspace. -/
def seedState (buf : Ptr) (s : SvmState) (recipient : AccountView) : SvmState :=
  let s := s.writeU64 (buf + 0) 0x31762d746c756176
  let s := s.writeU64 (buf + 8 + 0) buf
  let s := s.writeU64 (buf + 8 + 8) 8
  let s := s.writeU64 (buf + 8 + 16) (AccountView.keyPtr recipient)
  s.writeU64 (buf + 8 + 24) 32

def signedSeedState (s : SvmState) (buf : Ptr) : SvmState :=
  (s.writeU64 (buf + 8 + 32) (buf + 88)).writeU64 (buf + 8 + 40) 1

/-- The state produced by clearing all eighteen account-data words. The totality
lemma below proves that the error fallback is unreachable. -/
@[irreducible] def zero18State (s : SvmState) (data : Ptr) : SvmState :=
  match zeroWords data 0 18 s with
  | .ok _ t => t
  | .err _ t => t

private theorem zero_total (base : Ptr) (n : Nat) :
    ∀ off count s, count.toNat = n → ∃ t, zeroWords base off count s = .ok () t := by
  induction n with
  | zero =>
    intro off count s hn
    have h : count = 0 := UInt64.toNat_inj.mp hn
    subst count
    rw [zeroWords.eq_def]
    exact ⟨s, rfl⟩
  | succ n ih =>
    intro off count s hn
    have hne : (count == 0) = false :=
      beq_false_of_ne (fun h => by subst count; exact Nat.noConfusion hn)
    have hOne : (1 : UInt64).toNat = 1 := rfl
    have hSub : (count - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by omega), hOne, hn]
      omega
    obtain ⟨t, recur⟩ := ih (off + 8) (count - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨t, ?_⟩
    rw [zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64,
      Bind.bind, SolanaM.bind]
    exact recur

private theorem zero18_run (s : SvmState) (data : Ptr) :
    zeroWords data 0 18 s = .ok () (zero18State s data) := by
  obtain ⟨t, run⟩ := zero_total data 18 0 18 s rfl
  unfold zero18State
  rw [run]

/-- The zeroing helper clears every byte and preserves every byte outside the
144-byte state; the bound is ordinary runtime pointer geometry. -/
theorem zero18_bytes (s : SvmState) (data : Ptr)
    (bound : data.toNat + 144 < 2 ^ 64) :
    (∀ x, data.toNat ≤ x.toNat → x.toNat < data.toNat + 144 →
      (zero18State s data).mem x = 0) ∧
    (∀ x, x.toNat < data.toNat ∨ data.toNat + 144 ≤ x.toNat →
      (zero18State s data).mem x = s.mem x) := by
  have facts := zeroWords_exact data 0 18 s (zero18State s data)
    (by simpa using bound) (zero18_run s data)
  simpa using facts.2

/-- Exact initialized memory, including sequential reads and every final write.
This definition does not silently assume source/destination nonaliasing. -/
def initializedState (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump : Ptr) : SvmState :=
  let data := AccountView.dataPtr vault
  let s := zero18State s data
  let s := copied s (data + keyAOff) (AccountView.keyPtr keyA)
  let s := copied s (data + keyBOff) (AccountView.keyPtr keyB)
  let s := copied s (data + keyCOff) (AccountView.keyPtr keyC)
  let s := copied s (data + ownerOff) (AccountView.keyPtr recipient)
  let s := s.writeU8 (data + bumpOff) (s.readU8 (bump + 0))
  s.writeU64 (data + 0) magic

/-- Exact operational characterization of initialization. All nontrivial state
transitions remaining in the RHS are actual PDA/System syscall boundaries; the
account writes and canonical-key comparison are derived from the implementation.
No initialized-state or preservation conclusion is assumed. -/
theorem initialize_ok_iff (buf : Ptr) (s t : SvmState)
    (vault recipient keyA keyB keyC system : AccountView) (programId : Ptr) :
    initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t ↔
        ∃ pdaState allocated assigned,
      sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
        (seedState buf s recipient) = .ok 0 pdaState ∧
      readPubkey pdaState (AccountView.keyPtr vault) = readPubkey pdaState (buf + 56) ∧
      SystemKey (signedSeedState pdaState buf) system ∧
      sysInvokeSignedC (buf + 96) (buf + 96 + 56) 1 (buf + 96 + 152) 1
        (allocationState (signedSeedState pdaState buf) system vault (buf + 8) (buf + 96)) =
          .ok 0 allocated ∧
      SystemKey allocated system ∧
      sysInvokeSignedC (buf + 96) (buf + 96 + 56) 1 (buf + 96 + 152) 1
        (assignmentState allocated system vault programId (buf + 8) (buf + 96)) = .ok 0 assigned ∧
      readPubkey assigned (AccountView.ownerPtr vault) = readPubkey assigned programId ∧
      assigned.readU64 (vault + ABI.accDataLenOffset) = stateSize ∧
      t = initializedState assigned vault recipient keyA keyB keyC (buf + 88) := by
  simp [initializeVaultAt, bind_ok_iff, unit_exists, storeU64_ok_iff,
    require_ok_iff, requireKeyEq_ok_iff, allocate_ok_iff, assign_ok_iff,
    AccountView.dataLen, rawLoadU64_ok_iff, zero18_run, copy_run, loadU8_ok_iff,
    storeU8_ok_iff, tryFindProgramAddress, seedState, signedSeedState, initializedState,
    and_assoc]
  constructor
  · rintro ⟨rc, p, call, rfl, rest⟩
    exact ⟨p, call, rest⟩
  · rintro ⟨p, call, rest⟩
    exact ⟨0, p, call, rfl, rest⟩

/-- The actual initializer always writes the fixed version/discriminator word. -/
theorem initialized_magic (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump : Ptr) :
    (initializedState s vault recipient keyA keyB keyC bump).readU64
      (AccountView.dataPtr vault) = magic := by
  unfold initializedState
  simp only [UInt64.add_zero, SvmState.readU64_writeU64_same]

theorem initialize_magic {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    t.readU64 (AccountView.dataPtr vault) = magic := by
  obtain ⟨_, _, assigned, _, _, _, _, _, _, _, _, rfl⟩ := (initialize_ok_iff ..).mp run
  exact initialized_magic assigned vault recipient keyA keyB keyC _


private theorem applied_pda_witness (result : Option (List UInt8 × UInt8))
    {s t : SvmState} {address bumpPtr : Ptr}
    (run : applyPdaResult address bumpPtr s result = .ok 0 t) :
    ∃ digest bump, result = some (digest, bump) ∧
      t = (s.writeU8 bumpPtr bump).writeBytes address digest := by
  cases result with
  | none => cases run
  | some pair =>
    rcases pair with ⟨digest, bump⟩
    by_cases invalid : (address == 0 || bumpPtr == 0 ||
      (address.toNat ≤ bumpPtr.toNat && bumpPtr.toNat < address.toNat + 32)) = true
    · simp [applyPdaResult, invalid] at run
    · have stateEq : t = (s.writeU8 bumpPtr bump).writeBytes address digest := by
        simpa [applyPdaResult, invalid] using run.symm
      exact ⟨digest, bump, rfl, stateEq⟩

/-- Inverting the actual PDA syscall exposes its SHA-256/off-curve search result.
This does not assume a PDA result, bump, or hash equality as a premise. -/
theorem pda_success_witness {s t : SvmState} {seeds count programId address bumpPtr : Ptr}
    (run : sysTryFindProgramAddress seeds count programId address bumpPtr s = .ok 0 t) :
    ∃ bytes digest bump,
      decodeSignerSeedGroup s.mem seeds count.toNat = some bytes ∧
      tryFindPda bytes (s.readBytes programId 32) = some (digest, bump) ∧
      t = (s.writeU8 bumpPtr bump).writeBytes address digest := by
  unfold sysTryFindProgramAddress at run
  split at run
  · cases run
  · cases decoded : decodeSignerSeedGroup s.mem seeds count.toNat with
    | none => simp only [decoded] at run; cases run
    | some bytes =>
      simp only [decoded] at run
      split at run
      · cases run
      · change applyPdaResult address bumpPtr s
          (tryFindPda bytes (s.readBytes programId 32)) = .ok 0 t at run
        obtain ⟨digest, bump, found, stateEq⟩ := applied_pda_witness _ run
        exact ⟨bytes, digest, bump, rfl, found, stateEq⟩

/-- Successful initialization computes a canonical (largest accepted bump)
off-curve PDA from the concrete seed descriptors it just wrote, and compares
that result against the vault key before either System call. -/
theorem initialize_canonical_search {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
        ∃ bytes digest bump pdaState,
      decodeSignerSeedGroup (seedState buf s recipient).mem (buf + 8) 2 = some bytes ∧
      pdaState = ((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest ∧
      readPubkey pdaState (AccountView.keyPtr vault) = readPubkey pdaState (buf + 56) ∧
      1 ≤ bump.toNat ∧ bump.toNat ≤ 255 ∧
      digest = Sha256.hash (bytes ++ [bump] ++ (seedState buf s recipient).readBytes programId 32 ++ pdaMarkerBytes) ∧
      digest.length = 32 ∧ Ed25519.isOffCurveBytes digest = true ∧
      (∀ larger : Nat, bump.toNat < larger → larger ≤ 255 →
        Ed25519.isOffCurveBytes (Sha256.hash
          (bytes ++ [UInt8.ofNat larger] ++ (seedState buf s recipient).readBytes programId 32 ++ pdaMarkerBytes)) = false) := by
  obtain ⟨pdaState, _, _, pdaRun, matched, _⟩ := (initialize_ok_iff ..).mp run
  obtain ⟨bytes, digest, bump, decoded, found, stateEq⟩ := pda_success_witness pdaRun
  obtain ⟨lower, upper, hashed, length, offcurve, maximal⟩ := tryFindPda_some_spec _ _ found
  exact ⟨bytes, digest, bump, pdaState, decoded, stateEq, matched,
    lower, upper, hashed, length, offcurve, maximal⟩

/-- Continuation success given the three actual modeled syscall equations and
post-CPI guard facts (assigned owner and data length), plus the canonical-key
comparison and System pins. This is not a genesis witness or full constructive
creation theorem: those premises still require derivation from initial inputs
and the native System model. -/
theorem initialize_succeeds_given_syscalls (buf : Ptr) (s pdaState allocated assigned : SvmState)
    (vault recipient keyA keyB keyC system : AccountView) (programId : Ptr)
    (pda : sysTryFindProgramAddress (buf + 8) 2 programId
      (buf + 56) (buf + 88) (seedState buf s recipient) = .ok 0 pdaState)
    (canonical : readPubkey pdaState (AccountView.keyPtr vault) =
      readPubkey pdaState (buf + 56))
    (systemBeforeAllocate : SystemKey (signedSeedState pdaState (buf)) system)
    (allocate : sysInvokeSignedC (buf + 96) (buf + 96 + 56) 1
      (buf + 96 + 152) 1
      (allocationState (signedSeedState pdaState (buf)) system vault
        (buf + 8) (buf + 96)) = .ok 0 allocated)
    (systemBeforeAssign : SystemKey allocated system)
    (assign : sysInvokeSignedC (buf + 96) (buf + 96 + 56) 1
      (buf + 96 + 152) 1
      (assignmentState allocated system vault programId (buf + 8)
        (buf + 96)) = .ok 0 assigned)
    (owner : readPubkey assigned (AccountView.ownerPtr vault) = readPubkey assigned programId)
    (length : assigned.readU64 (vault + ABI.accDataLenOffset) = stateSize) :
    initializeVaultAt buf vault recipient keyA keyB keyC system programId s =
      .ok () (initializedState assigned vault recipient keyA keyB keyC (buf + 88)) :=
  (initialize_ok_iff ..).mpr ⟨pdaState, allocated, assigned, pda, canonical,
    systemBeforeAllocate, allocate, systemBeforeAssign, assign, owner, length, rfl⟩

/-- Byte framing used to connect initialization copies to the supplied keys. -/
def OutsideState (before after : SvmState) (data : Ptr) : Prop :=
  ∀ x, ¬ inSpan data 144 x → after.mem x = before.mem x

private theorem source_unchanged {before after : SvmState} {data source : Ptr}
    (frame : OutsideState before after data)
    (sourceBound : source.toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint data 144 source 32) :
    readPubkey after source = readPubkey before source := by
  apply readPubkey_eq_of_memEqRange sourceBound
  intro x inside
  exact frame x (not_inSpan_of_spansDisjoint separate inside)

private theorem copy_step (before after : SvmState) (data off source : Ptr)
    (frame : OutsideState before after data)
    (bound : data.toNat + 144 < 2 ^ 64) (fits : off.toNat + 32 ≤ 144)
    (sourceBound : source.toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint data 144 source 32) :
    copied after (data + off) source =
      writePubkey after (data + off) (readPubkey before source) ∧
    OutsideState before (copied after (data + off) source) data := by
  have offsetNat : (data + off).toNat = data.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have dstBound : (data + off).toNat + 32 ≤ 2 ^ 64 := by rw [offsetNat]; omega
  have disjoint : spansDisjoint (data + off) 32 source 32 := by
    change data.toNat + 144 ≤ source.toNat ∨ source.toNat + 32 ≤ data.toNat at separate
    change (data + off).toNat + 32 ≤ source.toNat ∨ source.toNat + 32 ≤ (data + off).toNat
    rw [offsetNat]
    rcases separate with left | right
    · left; omega
    · right; omega
  have copiedEq := (pubkeyCopy_ok_iff (data + off) source after _ disjoint dstBound sourceBound).mp
    (copy_run after (data + off) source)
  rw [source_unchanged frame sourceBound separate] at copiedEq
  refine ⟨copiedEq, ?_⟩
  intro x outside
  rw [copiedEq, mem_writePubkey_outside_span _ _ _ _ dstBound]
  · exact frame x outside
  · intro inside
    apply outside
    change (data + off).toNat ≤ x.toNat ∧ x.toNat < (data + off).toNat + 32 at inside
    change data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 144
    rw [offsetNat] at inside
    omega

private theorem read_key_after_byte (s : SvmState) (data off : Ptr) (value : UInt8)
    (bound : data.toNat + 144 < 2 ^ 64) (fits : off.toNat + 32 ≤ 136) :
    readPubkey (s.writeU8 (data + 136) value) (data + off) = readPubkey s (data + off) := by
  have offsetNat : (data + off).toNat = data.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have bumpNat : (data + 136).toNat = data.toNat + 136 :=
    u64_add_toNat_noWrap (by change data.toNat + 136 < 2 ^ 64; omega)
  apply readPubkey_eq_of_memEqRange (by rw [offsetNat]; omega)
  intro x inside
  apply mem_writeU8_ne
  intro equal
  subst x
  unfold inSpan at inside
  rw [offsetNat, bumpNat] at inside
  change data.toNat + off.toNat ≤ data.toNat + 136 ∧
    data.toNat + 136 < data.toNat + off.toNat + 32 at inside
  omega

/-- The final four 32-byte fields equal the supplied account keys. Premises are
only bounded, disjoint memory geometry. Here `s` is the state after System CPI;
framing these keys through earlier syscalls remains a separate obligation. -/
theorem initialized_keys (s : SvmState) (vault recipient keyA keyB keyC : AccountView) (bump : Ptr)
    (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (sources : ∀ p, p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨
        p = AccountView.keyPtr keyC ∨ p = AccountView.keyPtr recipient →
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (AccountView.dataPtr vault) 144 p 32) :
    let t := initializedState s vault recipient keyA keyB keyC bump
    readPubkey t (AccountView.dataPtr vault + keyAOff) = readPubkey s (AccountView.keyPtr keyA) ∧
    readPubkey t (AccountView.dataPtr vault + keyBOff) = readPubkey s (AccountView.keyPtr keyB) ∧
    readPubkey t (AccountView.dataPtr vault + keyCOff) = readPubkey s (AccountView.keyPtr keyC) ∧
    readPubkey t (AccountView.dataPtr vault + ownerOff) = readPubkey s (AccountView.keyPtr recipient) := by
  let data := AccountView.dataPtr vault
  let s0 := zero18State s data
  let s1 := copied s0 (data + 8) (AccountView.keyPtr keyA)
  let s2 := copied s1 (data + 40) (AccountView.keyPtr keyB)
  let s3 := copied s2 (data + 72) (AccountView.keyPtr keyC)
  let s4 := copied s3 (data + 104) (AccountView.keyPtr recipient)
  have frame0 : OutsideState s s0 data := by
    intro x outside
    apply (zero18_bytes s data bound).2 x
    unfold inSpan at outside
    change ¬ (data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 144) at outside
    omega
  have a := sources (AccountView.keyPtr keyA) (Or.inl rfl)
  have b := sources (AccountView.keyPtr keyB) (Or.inr (Or.inl rfl))
  have c := sources (AccountView.keyPtr keyC) (Or.inr (Or.inr (Or.inl rfl)))
  have o := sources (AccountView.keyPtr recipient) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, frame1⟩ := copy_step s s0 data 8 _ frame0 bound (by decide) a.1 a.2
  obtain ⟨h2, frame2⟩ := copy_step s s1 data 40 _ frame1 bound (by decide) b.1 b.2
  obtain ⟨h3, frame3⟩ := copy_step s s2 data 72 _ frame2 bound (by decide) c.1 c.2
  obtain ⟨h4, _⟩ := copy_step s s3 data 104 _ frame3 bound (by decide) o.1 o.2
  change s1 = _ at h1
  change s2 = _ at h2
  change s3 = _ at h3
  change s4 = _ at h4
  change
    readPubkey ((s4.writeU8 (data + 136) (s4.readU8 (bump + 0))).writeU64 (data + 0) magic) (data + 8) = _ ∧
    readPubkey ((s4.writeU8 (data + 136) (s4.readU8 (bump + 0))).writeU64 (data + 0) magic) (data + 40) = _ ∧
    readPubkey ((s4.writeU8 (data + 136) (s4.readU8 (bump + 0))).writeU64 (data + 0) magic) (data + 72) = _ ∧
    readPubkey ((s4.writeU8 (data + 136) (s4.readU8 (bump + 0))).writeU64 (data + 0) magic) (data + 104) = _
  have dataBound : data.toNat + 144 < 2 ^ 64 := bound
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [readPubkey_writeU64_field_disj _ data _ 0 _ (by decide) (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega),
      read_key_after_byte _ data _ _ dataBound (by decide), h4, h3, h2, h1]
    repeat rw [readPubkey_writePubkey_field_disj _ data _ _ _ (by decide)
      (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
    apply readPubkey_writePubkey_same
    rw [u64_add_toNat_noWrap (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]
    omega


private theorem zero_trace (base : Ptr) (n : Nat) :
    ∀ off count s t, count.toNat = n → zeroWords base off count s = .ok () t →
      t.cpiTrace = s.cpiTrace := by
  induction n with
  | zero =>
    intro off count s t hn run
    have h : count = 0 := UInt64.toNat_inj.mp hn
    subst count
    rw [zeroWords.eq_def] at run
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at run
    cases run
    rfl
  | succ n ih =>
    intro off count s t hn run
    have hne : (count == 0) = false :=
      beq_false_of_ne (fun h => by subst count; exact Nat.noConfusion hn)
    have hOne : (1 : UInt64).toNat = 1 := rfl
    have hSub : (count - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by omega), hOne, hn]
      omega
    rw [zeroWords.eq_def] at run
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64,
      Bind.bind, SolanaM.bind] at run
    have trace := ih (off + 8) (count - 1) (s.writeU64 (base + off) 0) t hSub run
    exact trace

private theorem copied_trace (s : SvmState) (dst src : Ptr) :
    (copied s dst src).cpiTrace = s.cpiTrace := by
  unfold copied
  rfl

private theorem initialized_trace (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump : Ptr) :
    (initializedState s vault recipient keyA keyB keyC bump).cpiTrace = s.cpiTrace := by
  unfold initializedState
  rw [writeU64_cpiTrace, writeU8_cpiTrace, copied_trace, copied_trace, copied_trace, copied_trace]
  exact zero_trace (AccountView.dataPtr vault) 18 0 18 s _ rfl (zero18_run s _)

/-- The actual allocation adapter contributes exactly one committed CPI. -/
theorem allocate_one_cpi {s t : SvmState} {system vault seeds buffer : Ptr}
    (run : allocateVault system vault seeds buffer s = .ok () t) :
    t.cpiTrace.length = s.cpiTrace.length + 1 := by
  obtain ⟨_, call⟩ := (allocate_ok_iff ..).mp run
  have trace := (sysInvokeSignedC_cpiTrace_spec buffer (buffer + 56) 1
    (buffer + 152) 1 _ t 0 call).1 rfl
  rw [trace, List.length_append]
  rfl

/-- The actual assignment adapter contributes exactly one committed CPI. -/
theorem assign_one_cpi {s t : SvmState} {system vault programId seeds buffer : Ptr}
    (run : assignVault system vault programId seeds buffer s = .ok () t) :
    t.cpiTrace.length = s.cpiTrace.length + 1 := by
  obtain ⟨_, call⟩ := (assign_ok_iff ..).mp run
  have trace := (sysInvokeSignedC_cpiTrace_spec buffer (buffer + 56) 1
    (buffer + 152) 1 _ t 0 call).1 rfl
  rw [trace, List.length_append]
  simp only [assignmentState, instructionState, infoState, metaState,
    writeU64_cpiTrace, writeU8_cpiTrace, writeU32_cpiTrace, copied_trace, signerState, List.length_cons,
    List.length_nil]

/-- Successful initialization makes exactly its Allocate and Assign calls;
there are no additional CPI calls in the derivation or initialization writes. -/
theorem initialize_two_cpis {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    t.cpiTrace.length = s.cpiTrace.length + 2 := by
  obtain ⟨pdaState, allocated, assigned, pdaRun, _, sysA, callA, sysB, callB, _, _, rfl⟩ :=
    (initialize_ok_iff ..).mp run
  have alloc := allocate_one_cpi ((allocate_ok_iff ..).mpr ⟨sysA, callA⟩)
  have assign := assign_one_cpi ((assign_ok_iff ..).mpr ⟨sysB, callB⟩)
  obtain ⟨_, _, _, _, _, stateEq⟩ := pda_success_witness pdaRun
  have pdaTrace : pdaState.cpiTrace = s.cpiTrace := by
    rw [stateEq, writeBytes_cpiTrace, writeU8_cpiTrace]
    rfl
  rw [initialized_trace, assign]
  change allocated.cpiTrace.length + 1 = s.cpiTrace.length + 2
  change allocated.cpiTrace.length = pdaState.cpiTrace.length + 1 at alloc
  rw [alloc, pdaTrace]


/-- The legacy standalone initializer allocates scratch and calls the same
buffer-taking body certified for public dispatch. -/
theorem initialize_wrapper (s : SvmState)
    (vault recipient keyA keyB keyC system : AccountView) (programId : Ptr) :
    initializeVault vault recipient keyA keyB keyC system programId s =
      initializeVaultAt (s.stackSp - 264) vault recipient keyA keyB keyC system programId
        { s with stackSp := s.stackSp - 264 } := by
  simp only [initializeVault, stackAlloc, rawStackAlloc, Bind.bind, SolanaM.bind]
  rfl

end VaultV1.Proofs.Create
