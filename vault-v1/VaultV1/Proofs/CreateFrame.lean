import VaultV1.Proofs.CreateDerivation
import VaultV1.Proofs.CreateCpi

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Runtime pointer geometry for the fixed initializer and its two adapters.
These are bounds/separation conditions, never account-preservation conclusions. -/
structure InitGeometry (buf : Ptr) (vault system : AccountView) : Prop where
  scratch : (buf).toNat + 264 < 2 ^ 64
  systemBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64
  systemSeparate : spansDisjoint (buf) 264 (AccountView.keyPtr system) 32
  ownerBound : (AccountView.ownerPtr vault).toNat + 32 ≤ 2 ^ 64
  lengthBound : (vault + ABI.accLamportsOffset + 8).toNat + 8 ≤ 2 ^ 64
  dataBound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64

/-- A source key lies outside scratch and every field written by native creation. -/
structure SourceGeometry (buf : Ptr) (vault : AccountView) (p : Ptr) : Prop where
  bound : p.toNat + 32 ≤ 2 ^ 64
  scratch : spansDisjoint (buf) 264 p 32
  owner : spansDisjoint (AccountView.ownerPtr vault) 32 p 32
  length : spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 p 32
  data : spansDisjoint (AccountView.dataPtr vault) 144 p 32

theorem bytes_handler (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    (s.writeBytes p bytes).cpiHandler = s.cpiHandler := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 p b) (p + 1)

theorem allocation_handler (s : SvmState) (system vault seeds buffer : Ptr) :
    (allocationState s system vault seeds buffer).cpiHandler = s.cpiHandler := rfl

theorem signed_seed_frame (s : SvmState) (b x : Ptr)
    (bound : b.toNat + 264 < 2 ^ 64) (outside : ¬ inSpan b 264 x) :
    (signedSeedState s b).mem x = s.mem x := by
  have keep (off value : UInt64) (small : off.toNat + 8 ≤ 264) (u : SvmState) :
      (u.writeU64 (b + off) value).mem x = u.mem x := by
    have natOff : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply mem_writeU64_outside_span _ _ _ _ (by rw [natOff]; omega)
    intro inside
    apply outside
    change (b + off).toNat ≤ x.toNat ∧ x.toNat < (b + off).toNat + 8 at inside
    rw [natOff] at inside
    change b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 264
    omega
  unfold signedSeedState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [keep 48 1 (by decide), keep 40 (b + 88) (by decide)]

/-- The state after both actual native CPIs retains every original source key.
Native Allocate and Assign frames are proved from their actual opcode images;
no successful-CPI key-preservation assumption is introduced. -/
theorem initialize_source_frame {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    ∃ assigned,
      t = initializedState assigned vault recipient keyA keyB keyC (buf + 88) ∧
      ∀ p, SourceGeometry buf vault p → readPubkey assigned p = readPubkey s p := by
  obtain ⟨pdaState, allocated, assigned, pdaRun, _, sysA, callA, sysB, callB, _, _, final⟩ :=
    (initialize_ok_iff ..).mp run
  obtain ⟨_, digest, bump, _, found, pdaResult⟩ := pda_success_witness pdaRun
  have digestLength := (tryFindPda_some_spec _ _ found).2.2.2.1
  let b := buf
  have n96 : (b + 96).toNat = b.toNat + 96 :=
    u64_add_toNat_noWrap (by change b.toNat + 96 < 2 ^ 64; have := geometry.scratch; change b.toNat + 264 < 2 ^ 64 at this; omega)
  have scratchBound : (b + 96).toNat + 168 < 2 ^ 64 := by
    rw [n96]
    have := geometry.scratch
    change b.toNat + 264 < 2 ^ 64 at this
    omega
  have systemSeparate : spansDisjoint (b + 96) 168 (AccountView.keyPtr system) 32 := by
    have sep := geometry.systemSeparate
    change b.toNat + 264 ≤ (AccountView.keyPtr system).toNat ∨
      (AccountView.keyPtr system).toNat + 32 ≤ b.toNat at sep
    change (b + 96).toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨
      (AccountView.keyPtr system).toNat + 32 ≤ (b + 96).toNat
    rw [n96]
    omega
  have smallOutside (x : Ptr) (outside : ¬ inSpan b 264 x) : ¬ inSpan (b + 96) 168 x := by
    change ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 264) at outside
    change ¬ ((b + 96).toNat ≤ x.toNat ∧ x.toNat < (b + 96).toNat + 168)
    rw [n96]
    omega
  have pdaNative : pdaState.cpiHandler = defaultCpiHandler := by
    rw [pdaResult, bytes_handler]
    unfold seedState
    exact native
  have signedNative : (signedSeedState pdaState b).cpiHandler = defaultCpiHandler := pdaNative
  have allocRun := (allocate_ok_iff ..).mpr ⟨sysA, callA⟩
  have assignRun := (assign_ok_iff ..).mpr ⟨sysB, callB⟩
  obtain ⟨_, _, _, _, _, _, _, _, handlerSame⟩ :=
    sysInvokeSignedC_preserves_caller_meta (b + 96) (b + 96 + 56) 1 (b + 96 + 152) 1 _ allocated 0 callA
  have allocatedNative : allocated.cpiHandler = defaultCpiHandler := by
    rw [handlerSame, allocation_handler]
    exact signedNative
  refine ⟨assigned, final, ?_⟩
  intro p source
  have afterCpis : assigned.readBytes p 32 = pdaState.readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ source.bound
    intro x lo hi
    have inside : inSpan p 32 x := ⟨lo, hi⟩
    have outside := not_inSpan_of_spansDisjoint source.scratch inside
    have small := smallOutside x outside
    calc
      assigned.mem x = allocated.mem x := assign_native_frame allocatedNative scratchBound geometry.systemBound
        systemSeparate geometry.ownerBound assignRun x small (not_inSpan_of_spansDisjoint source.owner inside)
      _ = (signedSeedState pdaState b).mem x := allocate_native_frame signedNative scratchBound geometry.systemBound
        systemSeparate geometry.lengthBound (Nat.le_of_lt geometry.dataBound) allocRun x small
        (not_inSpan_of_spansDisjoint source.length inside) (not_inSpan_of_spansDisjoint source.data inside)
      _ = pdaState.mem x := signed_seed_frame pdaState b x geometry.scratch outside
  have original := pda_result_preserves_bytes buf s recipient digest bump p digestLength geometry.scratch source.bound source.scratch
  rw [← pdaResult] at original
  have bytes := afterCpis.trans original
  apply pubkeyToBytes_injective
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
  exact bytes

/-- Actual initializer success stores the original three keys and fixed recipient,
including preservation across native System allocation/assignment. -/
theorem initialize_original_keys {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (sources : ∀ p, p = AccountView.keyPtr keyA ∨ p = AccountView.keyPtr keyB ∨
      p = AccountView.keyPtr keyC ∨ p = AccountView.keyPtr recipient → SourceGeometry buf vault p)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    readPubkey t (AccountView.dataPtr vault + keyAOff) = readPubkey s (AccountView.keyPtr keyA) ∧
    readPubkey t (AccountView.dataPtr vault + keyBOff) = readPubkey s (AccountView.keyPtr keyB) ∧
    readPubkey t (AccountView.dataPtr vault + keyCOff) = readPubkey s (AccountView.keyPtr keyC) ∧
    readPubkey t (AccountView.dataPtr vault + ownerOff) = readPubkey s (AccountView.keyPtr recipient) := by
  obtain ⟨assigned, rfl, preserved⟩ := initialize_source_frame native geometry run
  have keys := initialized_keys assigned vault recipient keyA keyB keyC (buf + 88)
    geometry.dataBound (fun p member => ⟨(sources p member).bound, (sources p member).data⟩)
  rw [preserved _ (sources _ (Or.inl rfl)), preserved _ (sources _ (Or.inr (Or.inl rfl))),
    preserved _ (sources _ (Or.inr (Or.inr (Or.inl rfl)))),
    preserved _ (sources _ (Or.inr (Or.inr (Or.inr rfl))))] at keys
  exact keys

end VaultV1.Proofs.Create
