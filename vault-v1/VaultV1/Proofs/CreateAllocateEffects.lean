import VaultV1.Proofs.CreateAssignBase

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Derived account-memory frame for a successful native allocation starting
with the actual canonical-signature preparation. -/
theorem allocation_initial_frame (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (digestLength : (s.readBytes (AccountView.keyPtr vault) 32).length = 32)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat)
    (outsideLength : ¬ inSpan (vault + 80) 8 x)
    (outsideData : ¬ inSpan (vault + 88) 144 x) : t.mem x = s.mem x := by
  let v := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  have cfg := signing_configuration buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  have handler : v.cpiHandler = defaultCpiHandler := cfg.1.trans native
  have b96 := g.scratchOffset 96 (by decide)
  simp only [UInt64.reduceToNat] at b96
  have below := g.scratchBelow
  have sa := g.systemAbove
  have sg := g.init
  have frame := allocate_native_frame handler (by rw [b96]; have := g.scratchBound; omega)
    g.systemBound (by
      change (buf + 96).toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨ _
      rw [b96]; exact Or.inl (by omega)) sg.lengthBound
    (Nat.le_of_lt sg.dataBound) run x
    (by change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
        rw [b96]; omega)
    (by simpa only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd] using outsideLength) outsideData
  exact frame.trans (signing_account_frame buf s recipient _ bump digestLength g.scratchBound below x above)

/-- All fresh native allocation facts are obtained from its constructed exact
memory, rather than supplied as desired postconditions. -/
theorem allocation_initial_effects (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (owner : memIsZero32 s.mem (AccountView.ownerPtr vault) = true)
    (digestLength : (s.readBytes (AccountView.keyPtr vault) 32).length = 32)
    (info : CpiAccountInfo)
    (ip : info.infoPtr = buf + 96 + 56) (_op : info.ownerPtr = AccountView.ownerPtr vault)
    (lp : info.lamportsPtr = vault + ABI.accLamportsOffset) (dp : info.dataPtr = AccountView.dataPtr vault)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (memory : t.mem = allocationProposal
      (allocationState (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump)
        system vault (buf + 8) (buf + 96)).mem info) :
    t.readU64 (vault + 80) = 144 ∧
    memIsZero32 t.mem (AccountView.ownerPtr vault) = true ∧
    (∀ x, inSpan (vault + 88) 144 x → t.mem x = 0) := by
  have geometry := allocation_execution_geometry g info ip lp dp
  have length := (allocation_proposal_lengths (allocationState (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) system vault (buf + 8) (buf + 96)).mem info geometry.toAllocateGeometry).2
  rw [← memory, lp, memReadU64_eq_readU64] at length
  simp only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd] at length
  have vb := g.vaultBound
  have va := g.vaultAbove
  have n40 := g.vaultOffset 40 (by decide)
  have n80 := g.vaultOffset 80 (by decide)
  have n88 := g.vaultOffset 88 (by decide)
  simp only [UInt64.reduceToNat] at n40 n80 n88
  refine ⟨length, ?_, ?_⟩
  · rw [memIsZero32_iff_readPubkey]
    have same : readPubkey t (AccountView.ownerPtr vault) = readPubkey s (AccountView.ownerPtr vault) := by
      apply readPubkey_eq_of_memEqRange (by change (vault + 40).toNat + 32 ≤ 2 ^ 64; rw [n40]; omega)
      intro x inside
      change (vault + 40).toNat ≤ x.toNat ∧ x.toNat < (vault + 40).toNat + 32 at inside
      rw [n40] at inside
      apply allocation_initial_frame buf s t recipient system vault pid bump g native digestLength run x (by omega)
      · change ¬ ((vault + 80).toNat ≤ x.toNat ∧ x.toNat < (vault + 80).toNat + 8); rw [n80]; omega
      · change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144); rw [n88]; omega
    rw [same]
    exact (memIsZero32_iff_readPubkey s _).mp owner
  · intro x inside
    rw [memory]
    unfold allocationProposal
    apply memZeroBytes_inside
    simpa only [dp, AccountView.dataPtr, ABI.accDataOffset, inSpan, inSpanNat, UInt64.reduceToNat] using inside

/-- Account layout bounds survive Allocate. Other serialized slots begin after
the vault's reserved area; the only changed length is the vault's new 144. -/
theorem allocation_baseline_geometry (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (digestLength : (s.readBytes (AccountView.keyPtr vault) 32).length = 32)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (length : t.readU64 (vault + 80) = 144)
    (geometry : ∀ sl, sl ∈ s.cpiBaselineSlots → BaselineSlotGeometry s.mem sl.1)
    (separate : ∀ sl, sl ∈ s.cpiBaselineSlots → sl.1 = vault ∨ vault.toNat + 232 ≤ sl.1.toNat) :
    ∀ sl, sl ∈ s.cpiBaselineSlots → BaselineSlotGeometry t.mem sl.1 := by
  intro sl member
  have original := geometry sl member
  rcases separate sl member with eq | later
  · rw [eq]
    refine ⟨g.vaultAbove, ?_⟩
    rw [memReadU64_eq_readU64, length]
    have bound := g.vaultBound
    simp only [UInt64.reduceToNat]
    omega
  · have ob := original.bound
    have oa := original.above
    have n : (sl.1 + 80).toNat = sl.1.toNat + 80 := u64_add_toNat_noWrap (by change sl.1.toNat + 80 < 2 ^ 64; omega)
    have n80 := g.vaultOffset 80 (by decide)
    have n88 := g.vaultOffset 88 (by decide)
    simp only [UInt64.reduceToNat] at n80 n88
    have same : t.readU64 (sl.1 + 80) = s.readU64 (sl.1 + 80) := by
      apply readU64_eq_of_memEqRange (by rw [n]; omega)
      intro x inside
      change (sl.1 + 80).toNat ≤ x.toNat ∧ x.toNat < (sl.1 + 80).toNat + 8 at inside
      rw [n] at inside
      apply allocation_initial_frame buf s t recipient system vault pid bump g native digestLength run x (by omega)
      · change ¬ ((vault + 80).toNat ≤ x.toNat ∧ x.toNat < (vault + 80).toNat + 8); rw [n80]; omega
      · change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144); rw [n88]; omega
    refine ⟨oa, ?_⟩
    rw [memReadU64_eq_readU64, same]
    exact ob

end VaultV1.Proofs.Create
