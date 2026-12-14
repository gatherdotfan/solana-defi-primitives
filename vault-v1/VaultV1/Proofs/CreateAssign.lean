import VaultV1.Proofs.CreateAllocateEffects
import VaultV1.Proofs.CreateAssignPayload

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Forward Assign execution after the actual Allocate. The allocated-account
facts supplied here are derived by `allocation_initial_effects` in the complete
constructor; canonical admission and all runtime checks are derived here. -/
theorem assign_from_allocated (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8) (originalSigner : Bool)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true))
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (systemKey : SystemKey t system)
    (size : t.readU64 (vault + 80) = 144)
    (owner : memIsZero32 t.mem (AccountView.ownerPtr vault) = true)
    (zeroData : ∀ x, inSpan (vault + 88) 144 x → t.mem x = 0)
    (programNotSystem : readPubkey t pid ≠ Pubkey.zero)
    (baselineGeometry : ∀ sl, sl ∈ t.cpiBaselineSlots → BaselineSlotGeometry t.mem sl.1) :
    let u := assignmentState t system vault pid (buf + 8) (buf + 96)
    ∃ info assigned,
      assignVault system vault pid (buf + 8) (buf + 96) t = .ok () assigned ∧
      assigned.mem = assignmentProposal u.mem info (buf + 96 + 116) ∧
      info.ownerPtr = AccountView.ownerPtr vault := by
  let v := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  let a := allocationState v system vault (buf + 8) (buf + 96)
  let adapter := buf + 96
  let u := assignmentState t system vault pid (buf + 8) adapter
  let dataState := copied ((signerState t adapter (buf + 8)).writeU32 (adapter + 112 + 0) 1) (adapter + 112 + 4) pid
  let beforeInfo := assignmentPreInfoState t vault pid (buf + 8) adapter
  have below := g.scratchBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  have n96 := g.scratchOffset 96 (by decide)
  have n40 := g.vaultOffset 40 (by decide)
  have n72 := g.vaultOffset 72 (by decide)
  have n80 := g.vaultOffset 80 (by decide)
  have n88 := g.vaultOffset 88 (by decide)
  simp only [UInt64.reduceToNat] at n96 n40 n72 n80 n88
  have adapterBound : adapter.toNat + 168 < 2 ^ 64 := by change (buf + 96).toNat + 168 < 2 ^ 64; rw [n96]; have := g.scratchBound; omega
  have adapterBelow : adapter.toNat + 168 < ACC_MEM_LO.toNat := by change (buf + 96).toNat + 168 < _; rw [n96]; omega
  have accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset := by
    rw [UInt64.le_iff_toNat_le]; change ACC_MEM_LO.toNat ≤ (vault + 72).toNat; rw [n72]; omega
  have recipientNonzero : AccountView.keyPtr recipient ≠ 0 := by
    intro eq; have h := g.recipientAbove; rw [eq] at h; exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) h
  have adapterNonzero : adapter ≠ 0 := by
    intro eq; have h := congrArg UInt64.toNat eq
    change (buf + 96).toNat = 0 at h; rw [n96] at h; omega
  obtain ⟨pinned, admission, info, infos, signer, writable⟩ :=
    assignment_after_allocate_canonical_admission buf s t recipient system vault pid bump g.init
      (g.source_after g.recipientBound g.recipientAfterVault) g.source_vault
      g.seed_separation.1 g.seed_separation.2 g.nonzero recipientNonzero programLength canonical native run
      originalSigner accountMemory slot
  change (invocation u adapter).infos = [info] at infos
  obtain ⟨_, _, _, other, otherInfos, _, lam, dat, own⟩ :=
    marshaled_accounts dataState system vault adapter 36 adapterBound
  change (invocation u adapter).infos = [other] at otherInfos
  have infoEq : other = info := List.singleton_inj.mp (otherInfos.symm.trans infos)
  subst other
  have lenInfo := marshaled_info_length dataState system vault adapter 36 adapterBound info infos
  have ip := lenInfo.1
  have outsideScratch (x : Ptr) (xa : ACC_MEM_LO.toNat ≤ x.toNat) : ¬ inSpan adapter 168 x := by
    change ¬ (adapter.toNat ≤ x.toNat ∧ x.toNat < adapter.toNat + 168); omega
  have uFrame (x : Ptr) (xa : ACC_MEM_LO.toNat ≤ x.toNat) : u.mem x = t.mem x :=
    assignment_scratch_frame t system vault pid (buf + 8) adapter x adapterBound (outsideScratch x xa)
  have beforeFrame (x : Ptr) (xa : ACC_MEM_LO.toNat ≤ x.toNat) : beforeInfo.mem x = t.mem x :=
    assignment_preinfo_frame t vault pid (buf + 8) adapter x adapterBound (outsideScratch x xa)
  have sizeInfo : info.dataLen = 144 := lenInfo.2.trans ((account_word_frame
    (by change ACC_MEM_LO.toNat ≤ (vault + 80).toNat; rw [n80]; omega)
    (by change (vault + 80).toNat + 8 ≤ 2 ^ 64; rw [n80]; omega) beforeFrame).trans size)
  have sizeSlot : memReadU64 u.mem (info.lamportsPtr + 8) = 144 := by
    rw [lam, memReadU64_eq_readU64]
    simp only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd]
    exact (account_word_frame (by rw [n80]; omega) (by rw [n80]; omega) uFrame).trans size
  have sizeWord : memReadU64 u.mem (info.infoPtr + 16) = 144 := by
    exact (invocation_info_length u adapter info infos).trans sizeInfo
  have owned : memIsZero32 u.mem info.ownerPtr = true := by
    rw [own, memIsZero32_iff_readPubkey, account_key_frame
      (by change ACC_MEM_LO.toNat ≤ (vault + 40).toNat; rw [n40]; omega)
      (by change (vault + 40).toNat + 32 ≤ 2 ^ 64; rw [n40]; omega) uFrame]
    exact (memIsZero32_iff_readPubkey t _).mp owner
  have allZero : memAllZero u.mem info.dataPtr info.dataLen.toNat = true := by
    rw [dat, sizeInfo]
    apply all_zero_of_bytes _ _ _ (by change (vault + 88).toNat + 144 < 2 ^ 64; rw [n88]; omega)
    intro x inside
    have aboveX : ACC_MEM_LO.toNat ≤ x.toNat := by
      change (vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144 at inside
      rw [n88] at inside; omega
    rw [uFrame x aboveX]
    exact zeroData x inside
  have wire := assignment_wire t system vault pid (buf + 8) adapter adapterBound
  have payload := assignment_payload t system vault pid (buf + 8) adapter adapterBound g.programBound
    (by have := g.programAbove; omega)
  have different : memEq32 u.mem info.ownerPtr ((invocation u adapter).dataPtr + 4) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have same := (memEq32_iff_readPubkey u _ _).mp eq
    rw [wire.2.1] at same
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at same
    rw [payload] at same
    exact programNotSystem (same.symm.trans ((memIsZero32_iff_readPubkey u _).mp owned))
  obtain ⟨_, allocateCall⟩ := (allocate_ok_iff ..).mp run
  obtain ⟨_, _, _, _, _, _, _, _, handlerT⟩ :=
    sysInvokeSignedC_preserves_caller_meta adapter (adapter + 56) 1 (adapter + 152) 1 a t 0 allocateCall
  obtain ⟨_, _, baselineT, budgetT⟩ := syscall_runtime_metadata allocateCall
  change t.cpiBaselineMem = (if a.cpiBaselineMem.isSome then some t.mem else a.cpiBaselineMem) at baselineT
  obtain ⟨handlerV, _, _, _⟩ := signing_configuration buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  have nativeT : t.cpiHandler = defaultCpiHandler := handlerT.trans ((allocation_handler v system vault (buf + 8) adapter).trans (handlerV.trans native))
  obtain ⟨handlerU, baselineU, slotsU, budgetU⟩ := assignment_configuration t system vault pid (buf + 8) adapter
  have consistent : ∀ baseline, t.cpiBaselineMem = some baseline → ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = baseline x := by
    intro baseline eq x _
    rw [baselineT] at eq
    cases h : a.cpiBaselineMem with
    | none => simp [h] at eq
    | some old => simp only [h, Option.isSome_some, ↓reduceIte, Option.some.injEq] at eq; rw [← eq]
  have sysSeparate : spansDisjoint adapter 168 (AccountView.keyPtr system) 32 :=
    Or.inl (by have := g.systemAbove; change adapter.toNat + 168 ≤ _; omega)
  have isSystem := assignment_is_system t system vault pid (buf + 8) adapter adapterBound g.systemBound sysSeparate systemKey
  obtain ⟨assigned, call, memory⟩ := assign_syscall_succeeds u adapter info adapterBound adapterNonzero
    (handlerU.trans nativeT) isSystem wire.1 wire.2.2.1 infos signer writable sizeInfo owned allZero different
    sizeWord sizeSlot (assignment_execution_geometry g info ip own lam) admission pinned
    (baseline_from_consistency baselineU slotsU baselineGeometry consistent uFrame)
    (by rw [budgetU]; exact budgetT)
  refine ⟨info, assigned, (assign_ok_iff t assigned system vault pid (buf + 8) adapter).mpr ⟨systemKey, call⟩, ?_, own⟩
  have wirePtr : (invocation u adapter).dataPtr = adapter + 112 := wire.2.1
  rw [wirePtr] at memory
  change assigned.mem = assignmentProposal u.mem info (adapter + 116)
  simpa only [UInt64.add_assoc, UInt64.reduceAdd] using memory

end VaultV1.Proofs.Create
