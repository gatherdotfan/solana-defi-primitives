import VaultV1.Proofs.CreateFrame
import VaultV1.Proofs.CreateDataWrites

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Actual native creation changes only its scratch and the vault owner, length
and fixed 144-byte data. This frame is derived through both actual CPIs. -/
theorem initialize_prefix_frame {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    ∃ assigned,
      t = initializedState assigned vault recipient keyA keyB keyC (buf + 88) ∧
      ∀ x, ¬ inSpan (buf) 264 x →
        ¬ inSpan (AccountView.ownerPtr vault) 32 x →
        ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x →
        ¬ inSpan (AccountView.dataPtr vault) 144 x → assigned.mem x = s.mem x := by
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
  intro x outsideScratch outsideOwner outsideLength outsideData
  have small := smallOutside x outsideScratch
  have n56 : (b + 56).toNat = b.toNat + 56 :=
    u64_add_toNat_noWrap (by change b.toNat + 56 < 2 ^ 64; have := geometry.scratch; change b.toNat + 264 < 2 ^ 64 at this; omega)
  have n88 : (b + 88).toNat = b.toNat + 88 :=
    u64_add_toNat_noWrap (by change b.toNat + 88 < 2 ^ 64; have := geometry.scratch; change b.toNat + 264 < 2 ^ 64 at this; omega)
  have fullBound : b.toNat + 264 < 2 ^ 64 := geometry.scratch
  have outside : ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 264) := outsideScratch
  calc
    assigned.mem x = allocated.mem x := assign_native_frame allocatedNative scratchBound geometry.systemBound
      systemSeparate geometry.ownerBound assignRun x small outsideOwner
    _ = (signedSeedState pdaState b).mem x := allocate_native_frame signedNative scratchBound geometry.systemBound
      systemSeparate geometry.lengthBound (Nat.le_of_lt geometry.dataBound) allocRun x small outsideLength outsideData
    _ = pdaState.mem x := signed_seed_frame pdaState b x geometry.scratch outsideScratch
    _ = s.mem x := by
      rw [pdaResult]
      rw [SvmState.writeBytes_mem_outside _ (b + 56) digest x
        (by rw [digestLength, n56]; omega) (by rw [digestLength, n56]; omega)]
      rw [mem_writeU8_ne _ (b + 88) x bump (by intro eq; subst x; rw [n88] at outside; omega)]
      exact seed_frame buf s recipient x (by change b.toNat + 40 < 2 ^ 64; omega)
        (by change ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40); omega)

/-- Byte-level frame of the complete actual initializer, including final state writes. -/
theorem initialize_frame {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan (buf) 264 x)
    (outsideOwner : ¬ inSpan (AccountView.ownerPtr vault) 32 x)
    (outsideLength : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr vault) 144 x) : t.mem x = s.mem x := by
  obtain ⟨assigned, rfl, beforeWrites⟩ := initialize_prefix_frame native geometry run
  exact (initialized_frame assigned vault recipient keyA keyB keyC _ x geometry.dataBound outsideData).trans
    (beforeWrites x outsideScratch outsideOwner outsideLength outsideData)

/-- Every balance word disjoint from the initializer's exact write regions is
unchanged. This is native-state preservation, not conservation modulo 2^64. -/
theorem initialize_preserves_balance {buf : Ptr} {s t : SvmState}
    {vault recipient keyA keyB keyC system : AccountView} {programId p : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (wordBound : p.toNat + 8 ≤ 2 ^ 64)
    (scratch : spansDisjoint (buf) 264 p 8)
    (owner : spansDisjoint (AccountView.ownerPtr vault) 32 p 8)
    (length : spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 p 8)
    (data : spansDisjoint (AccountView.dataPtr vault) 144 p 8)
    (run : initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .ok () t) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_memEqRange wordBound
  intro x inside
  exact initialize_frame native geometry run x (not_inSpan_of_spansDisjoint scratch inside)
    (not_inSpan_of_spansDisjoint owner inside) (not_inSpan_of_spansDisjoint length inside)
    (not_inSpan_of_spansDisjoint data inside)

end VaultV1.Proofs.Create
