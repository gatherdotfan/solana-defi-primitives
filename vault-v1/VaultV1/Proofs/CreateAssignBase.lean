import VaultV1.Proofs.CreateAllocate
import VaultV1.Proofs.CreateAssignSigner

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

theorem InitializerGeometry.init {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) : InitGeometry buf vault system := by
  have v40 := g.vaultOffset 40 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  have below := g.scratchBelow
  have above := g.systemAbove
  have bound := g.vaultBound
  refine ⟨g.scratchBound, g.systemBound, ?_, ?_, ?_, ?_⟩
  · change buf.toNat + 264 ≤ (AccountView.keyPtr system).toNat ∨ _; exact Or.inl (by omega)
  all_goals simp only [AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset,
    UInt64.add_assoc, UInt64.reduceAdd, v40, v80, v88, UInt64.reduceToNat]; omega

theorem InitializerGeometry.source_after {buf vault recipient system programId p : Ptr}
    (g : InitializerGeometry buf vault recipient system programId)
    (bound : p.toNat + 32 ≤ 2 ^ 64) (afterVault : vault.toNat + 232 ≤ p.toNat) :
    SourceGeometry buf vault p := by
  have below := g.scratchBelow
  have above := g.vaultAbove
  have v40 := g.vaultOffset 40 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  all_goals simp only [spansDisjoint, AccountView.ownerPtr, AccountView.dataPtr, ABI.accLamportsOffset,
    UInt64.add_assoc, UInt64.reduceAdd, v40, v80, v88, UInt64.reduceToNat]; omega

theorem InitializerGeometry.source_vault {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) :
    SourceGeometry buf vault (AccountView.keyPtr vault) := by
  have below := g.scratchBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  have v8 := g.vaultOffset 8 (by decide)
  have v40 := g.vaultOffset 40 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  constructor
  all_goals simp only [spansDisjoint, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
    ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, v8, v40, v80, v88, UInt64.reduceToNat]; omega

theorem InitializerGeometry.seed_separation {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) :
    spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 buf 96 ∧
      spansDisjoint (AccountView.dataPtr vault) 144 buf 96 := by
  have below := g.scratchBelow
  have above := g.vaultAbove
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  simp only [spansDisjoint, AccountView.dataPtr, ABI.accLamportsOffset,
    UInt64.add_assoc, UInt64.reduceAdd, v80, v88, UInt64.reduceToNat]
  omega

theorem assignment_execution_geometry {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) (info : CpiAccountInfo)
    (infoPtr : info.infoPtr = buf + 96 + 56)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr vault)
    (lamportsPtr : info.lamportsPtr = vault + ABI.accLamportsOffset) : AssignExecutionGeometry info := by
  have v40 := g.vaultOffset 40 (by decide)
  have v72 := g.vaultOffset 72 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have b168 := g.scratchOffset 168 (by decide)
  have below := g.scratchBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  constructor
  all_goals simp only [infoPtr, ownerPtr, lamportsPtr, AccountView.ownerPtr, ABI.accLamportsOffset,
    UInt64.add_assoc, UInt64.reduceAdd, v40, v72, v80, b168, spansDisjoint, UInt64.reduceToNat]; omega

theorem assignment_configuration (s : SvmState) (system vault pid seeds buffer : Ptr) :
    let t := assignmentState s system vault pid seeds buffer
    t.cpiHandler = s.cpiHandler ∧ t.cpiBaselineMem = s.cpiBaselineMem ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots ∧ t.txDataAllocated = s.txDataAllocated := by
  have h := assignment_only_mem s system vault pid seeds buffer
  have h1 := congrArg SvmState.cpiHandler h
  have h2 := congrArg SvmState.cpiBaselineMem h
  have h3 := congrArg SvmState.cpiBaselineSlots h
  have h4 := congrArg SvmState.txDataAllocated h
  exact ⟨h1, h2, h3, h4⟩

/-- The state used immediately before Assign's account-info serialization. -/
def assignmentPreInfoState (s : SvmState) (vault pid seeds buffer : Ptr) : SvmState :=
  metaState (copied ((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 1)
    (buffer + 112 + 4) pid) buffer vault

theorem assignment_preinfo_frame (s : SvmState) (vault pid seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (outside : ¬ inSpan buffer 168 x) :
    (assignmentPreInfoState s vault pid seeds buffer).mem x = s.mem x := by
  have offset (k : Ptr) (fits : k.toNat ≤ 168) : (buffer + k).toNat = buffer.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have frame64 (s : SvmState) (k value : Ptr) (fits : k.toNat + 8 ≤ 168) :
      (s.writeU64 (buffer + k) value).mem x = s.mem x := by
    apply mem_writeU64_outside_span _ _ _ _ (by rw [offset k (by omega)]; omega)
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168) at outside
    change ¬ ((buffer + k).toNat ≤ x.toNat ∧ x.toNat < (buffer + k).toNat + 8)
    rw [offset k (by omega)]; omega
  have frame32 (s : SvmState) (k : Ptr) (value : UInt32) (fits : k.toNat + 4 ≤ 168) :
      (s.writeU32 (buffer + k) value).mem x = s.mem x := by
    apply mem_writeU32_outside _ _ _ _ (by rw [offset k (by omega)]; omega)
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168) at outside
    change ¬ ((buffer + k).toNat ≤ x.toNat ∧ x.toNat < (buffer + k).toNat + 4)
    rw [offset k (by omega)]; omega
  have frame8 (s : SvmState) (k : Ptr) (value : UInt8) (fits : k.toNat + 1 ≤ 168) :
      (s.writeU8 (buffer + k) value).mem x = s.mem x := by
    apply mem_writeU8_ne
    intro eq
    subst x
    have natOff := offset k (by omega)
    change ¬ (buffer.toNat ≤ (buffer + k).toNat ∧ (buffer + k).toNat < buffer.toNat + 168) at outside
    rw [natOff] at outside
    omega
  unfold assignmentPreInfoState metaState copied signerState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first | rw [frame64 _ _ _ (by decide)] | rw [frame32 _ _ _ (by decide)] | rw [frame8 _ _ _ (by decide)]

/-- Zeroed native allocation data has every byte equal to zero. -/
theorem all_zero_of_bytes (mem : Ptr → UInt8) (p : Ptr) (n : Nat)
    (bound : p.toNat + n < 2 ^ 64)
    (zero : ∀ x, inSpanNat p n x → mem x = 0) : memAllZero mem p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first := zero p ⟨Nat.le_refl _, by omega⟩
    have next : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by change p.toNat + 1 < 2 ^ 64; omega)
    simp only [memAllZero, first, beq_self_eq_true, Bool.true_and]
    apply ih (p + 1) (by rw [next]; omega)
    intro x inside
    apply zero
    change (p + 1).toNat ≤ x.toNat ∧ x.toNat < (p + 1).toNat + n at inside
    rw [next] at inside
    exact ⟨by omega, by omega⟩

/-- Decoder consistency for the one account-info record. -/
theorem invocation_info_length (s : SvmState) (buffer : Ptr) (info : CpiAccountInfo)
    (infos : (invocation s buffer).infos = [info]) :
    memReadU64 s.mem (info.infoPtr + 16) = info.dataLen := by
  change decodeCpiInfos s.mem (buffer + 56) 1 = [info] at infos
  simp only [decodeCpiInfos, List.cons.injEq] at infos
  rw [← infos.1]

end VaultV1.Proofs.Create
