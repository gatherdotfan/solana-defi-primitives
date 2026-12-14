import VaultV1.Proofs.CreateConstructionBase

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The actual two native System invocations execute from original input
conditions. Their account effects and runtime admission are constructed;
neither invocation success nor allocated/assigned state invariants are assumed. -/
theorem native_initial_cpis (buf : Ptr) (s : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8) (originalSigner : Bool)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler) (systemKey : SystemKey s system)
    (owner : memIsZero32 s.mem (AccountView.ownerPtr vault) = true)
    (empty : s.readU64 (vault + ABI.accDataLenOffset) = 0)
    (programNotSystem : readPubkey s pid ≠ Pubkey.zero)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true))
    (baselineGeometry : ∀ sl, sl ∈ s.cpiBaselineSlots → BaselineSlotGeometry s.mem sl.1)
    (baselineOrder : ∀ sl, sl ∈ s.cpiBaselineSlots → sl.1 = vault ∨ vault.toNat + 232 ≤ sl.1.toNat)
    (baselineConsistent : ∀ baseline, s.cpiBaselineMem = some baseline →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = baseline x)
    (budget : s.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ allocated assigned info,
      allocateVault system vault (buf + 8) (buf + 96)
        (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () allocated ∧
      assignVault system vault pid (buf + 8) (buf + 96) allocated = .ok () assigned ∧
      allocated.readU64 (vault + 80) = 144 ∧
      assigned.mem = assignmentProposal
        (assignmentState allocated system vault pid (buf + 8) (buf + 96)).mem info (buf + 96 + 116) ∧
      info.ownerPtr = AccountView.ownerPtr vault := by
  obtain ⟨allocationInfo, allocated, allocateRun, memory, ip, op, lp, dp⟩ :=
    allocate_from_initial buf s recipient system vault pid bump originalSigner g native systemKey owner empty
      programLength canonical slot baselineGeometry baselineConsistent budget
  have digestLength := (tryFindPda_some_spec _ _ canonical).2.2.2.1
  obtain ⟨size, stillOwned, zeroData⟩ := allocation_initial_effects buf s allocated recipient system vault pid bump
    g native owner digestLength allocationInfo ip op lp dp allocateRun memory
  have systemSame := allocation_after_key buf s allocated recipient system vault pid bump g native digestLength
    allocateRun (AccountView.keyPtr system) g.systemBound g.systemAfterVault
  have programSame := allocation_after_key buf s allocated recipient system vault pid bump g native digestLength
    allocateRun pid g.programBound g.programAfterVault
  have systemAllocated : SystemKey allocated system := by
    rw [systemKey_iff_zero, systemSame]
    exact (systemKey_iff_zero s system).mp systemKey
  have programAllocated : readPubkey allocated pid ≠ Pubkey.zero := by rw [programSame]; exact programNotSystem
  have slots := allocation_baseline_slots buf s allocated recipient system vault bump allocateRun
  have geometry : ∀ sl, sl ∈ allocated.cpiBaselineSlots → BaselineSlotGeometry allocated.mem sl.1 := by
    rw [slots]
    exact allocation_baseline_geometry buf s allocated recipient system vault pid bump g native digestLength
      allocateRun size baselineGeometry baselineOrder
  obtain ⟨info, assigned, assignRun, assignedMemory, assignedOwner⟩ := assign_from_allocated
    buf s allocated recipient system vault pid bump originalSigner g native programLength canonical slot allocateRun
      systemAllocated size stillOwned zeroData programAllocated geometry
  exact ⟨allocated, assigned, info, allocateRun, assignRun, size, assignedMemory, assignedOwner⟩

end VaultV1.Proofs.Create
