import VaultV1.Proofs.CreateAllocateBase

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Actual Allocate construction from original input accounts, canonical PDA
bytes, authenticated caller privileges, baseline consistency and resource
budget. No successful syscall, admission flag or allocated-state property is
assumed. -/
theorem allocate_from_initial (buf : Ptr) (s : SvmState)
    (recipient system vault : AccountView) (programId : Ptr) (bump : UInt8) (originalSigner : Bool)
    (g : InitializerGeometry buf vault recipient system programId)
    (native : s.cpiHandler = defaultCpiHandler) (systemKey : SystemKey s system)
    (owner : memIsZero32 s.mem (AccountView.ownerPtr vault) = true)
    (empty : s.readU64 (vault + ABI.accDataLenOffset) = 0)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true))
    (baselineGeometry : ∀ slot, slot ∈ s.cpiBaselineSlots → BaselineSlotGeometry s.mem slot.1)
    (baselineConsistent : ∀ baseline, s.cpiBaselineMem = some baseline →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = baseline x)
    (budget : s.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat) :
    let v := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
    let u := allocationState v system vault (buf + 8) (buf + 96)
    ∃ info t,
      allocateVault system vault (buf + 8) (buf + 96) v = .ok () t ∧
      t.mem = allocationProposal u.mem info ∧
      info.infoPtr = buf + 96 + 56 ∧ info.ownerPtr = AccountView.ownerPtr vault ∧
      info.lamportsPtr = vault + ABI.accLamportsOffset ∧ info.dataPtr = AccountView.dataPtr vault := by
  let digest := s.readBytes (AccountView.keyPtr vault) 32
  let v := signingState buf s recipient digest bump
  let u := allocationState v system vault (buf + 8) (buf + 96)
  let adapter := buf + 96
  let beforeInfo := allocationPreInfoState v vault (buf + 8) adapter
  let dataState := ((signerState v adapter (buf + 8)).writeU32 (adapter + 112 + 0) 8).writeU64
    (adapter + 112 + 4) stateSize
  have digestLength := (tryFindPda_some_spec _ _ canonical).2.2.2.1
  have n96 := g.scratchOffset 96 (by decide)
  have v8 := g.vaultOffset 8 (by decide)
  have v40 := g.vaultOffset 40 (by decide)
  have v72 := g.vaultOffset 72 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  simp only [UInt64.reduceToNat] at n96 v8 v40 v72 v80
  have below := g.scratchBelow
  have above := g.vaultAbove
  have vb := g.vaultBound
  have scratchBound := g.scratchBound
  have adapterBound : adapter.toNat + 168 < 2 ^ 64 := by change (buf + 96).toNat + 168 < 2 ^ 64; rw [n96]; omega
  have adapterNonzero : adapter ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    change (buf + 96).toNat = 0 at natEq
    rw [n96] at natEq
    omega
  have accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset := by
    rw [UInt64.le_iff_toNat_le]
    change ACC_MEM_LO.toNat ≤ (vault + 72).toNat
    rw [v72]
    omega
  have rSeparate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32 := by
    have ra := g.recipientAbove
    change buf.toNat + 264 ≤ (AccountView.keyPtr recipient).toNat ∨ _
    exact Or.inl (by omega)
  have vSeparate : spansDisjoint buf 264 (AccountView.keyPtr vault) 32 := by
    change buf.toNat + 264 ≤ (vault + 8).toNat ∨ _
    rw [v8]
    exact Or.inl (by omega)
  have vBound : (AccountView.keyPtr vault).toNat + 32 ≤ 2 ^ 64 := by
    change (vault + 8).toNat + 32 ≤ 2 ^ 64
    rw [v8]; omega
  have rNonzero : AccountView.keyPtr recipient ≠ 0 := by
    intro eq
    have ra := g.recipientAbove
    rw [eq] at ra
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) ra
  obtain ⟨pinned, admission, info, infos, signer, writable⟩ := allocation_canonical_admission
    buf s recipient system vault bump originalSigner scratchBound g.recipientBound rSeparate vBound vSeparate
    g.nonzero rNonzero programLength canonical accountMemory slot
  change (invocation u adapter).infos = [info] at infos
  obtain ⟨_, _, _, other, otherInfos, _, lam, dat, own⟩ :=
    marshaled_accounts dataState system vault adapter 12 adapterBound
  change (invocation u adapter).infos = [other] at otherInfos
  have infoEq : other = info := List.singleton_inj.mp (otherInfos.symm.trans infos)
  subst other
  have lengthInfo := marshaled_info_length dataState system vault adapter 12 adapterBound info infos
  have ip := lengthInfo.1
  have vFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x :=
    signing_account_frame buf s recipient digest bump digestLength scratchBound below
  have uFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x :=
    allocation_account_frame buf s recipient system vault digest bump digestLength scratchBound below
  have beforeFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → beforeInfo.mem x = s.mem x := by
    intro x xa
    exact (allocation_preinfo_frame v vault (buf + 8) adapter x adapterBound
      (by change ¬ (adapter.toNat ≤ x.toNat ∧ x.toNat < adapter.toNat + 168)
          change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
          rw [n96]; omega)).trans (vFrame x xa)
  have emptyInfo : info.dataLen = 0 := by
    have readSame := account_word_frame (before := s) (after := beforeInfo) (p := vault + ABI.accDataLenOffset)
      (by change ACC_MEM_LO.toNat ≤ (vault + 80).toNat; rw [v80]; omega)
      (by change (vault + 80).toNat + 8 ≤ 2 ^ 64; rw [v80]; omega) beforeFrame
    exact lengthInfo.2.trans (readSame.trans empty)
  have emptySlot : memReadU64 u.mem (info.lamportsPtr + 8) = 0 := by
    rw [lam, memReadU64_eq_readU64 u]
    simp only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd]
    exact (account_word_frame (by rw [v80]; omega) (by rw [v80]; omega) uFrame).trans empty
  have owned : memIsZero32 u.mem info.ownerPtr = true := by
    rw [own, memIsZero32_iff_readPubkey]
    rw [account_key_frame (before := s) (after := u)
      (by change ACC_MEM_LO.toNat ≤ (vault + 40).toNat; rw [v40]; omega)
      (by change (vault + 40).toNat + 32 ≤ 2 ^ 64; rw [v40]; omega) uFrame]
    exact (memIsZero32_iff_readPubkey s _).mp owner
  have systemV : SystemKey v system := by
    rw [systemKey_iff_zero, account_key_frame g.systemAbove g.systemBound vFrame]
    exact (systemKey_iff_zero s system).mp systemKey
  have sysSeparate : spansDisjoint adapter 168 (AccountView.keyPtr system) 32 := by
    have sa := g.systemAbove
    change (buf + 96).toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨ _
    rw [n96]
    exact Or.inl (by omega)
  have isSystem := allocation_is_system v system vault (buf + 8) adapter adapterBound g.systemBound sysSeparate systemV
  obtain ⟨handlerV, baselineV, slotsV, budgetV⟩ := signing_configuration buf s recipient digest bump
  obtain ⟨handlerU, baselineU, slotsU, budgetU⟩ := allocation_configuration v system vault (buf + 8) adapter
  have handler : u.cpiHandler = defaultCpiHandler := handlerU.trans (handlerV.trans native)
  have baselineEq : u.cpiBaselineMem = s.cpiBaselineMem := baselineU.trans baselineV
  have slotsEq : u.cpiBaselineSlots = s.cpiBaselineSlots := slotsU.trans slotsV
  have budgetEq : u.txDataAllocated = s.txDataAllocated := budgetU.trans budgetV
  have actualBudget : u.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat := by rw [budgetEq]; exact budget
  have wire := allocation_wire v system vault (buf + 8) adapter adapterBound
  have geometry := allocation_execution_geometry g info ip lam dat
  obtain ⟨t, call, memory⟩ := allocate_syscall_succeeds u adapter info adapterBound adapterNonzero handler
    isSystem wire.1 wire.2.2.1 infos signer writable emptyInfo owned wire.2.2.2.1 emptySlot geometry admission pinned
    (baseline_from_consistency baselineEq slotsEq baselineGeometry baselineConsistent uFrame) actualBudget
  exact ⟨info, t, (allocate_ok_iff v t system vault (buf + 8) adapter).mpr ⟨systemV, call⟩, memory, ip, own, lam, dat⟩

end VaultV1.Proofs.Create
