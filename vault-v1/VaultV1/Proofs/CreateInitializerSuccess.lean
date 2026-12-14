import VaultV1.Proofs.CreateConditions
import VaultV1.Proofs.CreateAssignEffects

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Constructive execution of the actual initializer from original input
conditions: canonical PDA search, native Allocate and Assign, post-CPI guards,
and final byte initialization are all derived. No successful call or final
account property is a premise. -/
theorem initialize_from_initial (buf : Ptr) (s : SvmState)
    (vault recipient keyA keyB keyC system : AccountView) (pid : Ptr)
    (bump : UInt8) (originalSigner : Bool)
    (h : InitializerInputs buf s vault recipient system pid bump originalSigner) :
    ∃ t, initializeVaultAt buf vault recipient keyA keyB keyC system pid s = .ok () t := by
  have g := h.geometry
  have recipientNonzero : AccountView.keyPtr recipient ≠ 0 := by
    intro eq
    have above := g.recipientAbove
    rw [eq] at above
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) above
  have programNonzero : pid ≠ 0 := by
    intro eq
    have above := g.programAbove
    rw [eq] at above
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) above
  have canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      (s.readBytes pid 32) = some (s.readBytes (AccountView.keyPtr vault) 32, bump) := by
    rw [h.programIdentity]; exact h.canonical
  obtain ⟨pdaRun, keyMatch⟩ := initializer_pda_succeeds buf s recipient vault pid bump
    g.scratchBound g.nonzero g.aligned recipientNonzero programNonzero g.pda_sources canonical
  obtain ⟨allocated, assigned, info, allocateRun, assignRun, size, memory, owner⟩ :=
    native_initial_cpis buf s recipient system vault pid bump originalSigner g h.native h.systemKey
      h.owner h.empty h.programNotSystem h.programLength h.canonical h.slot h.baselineGeometry
      h.baselineOrder h.baselineConsistent h.budget
  obtain ⟨assignedSize, assignedOwner⟩ := assigned_guards buf allocated assigned recipient system vault pid info
    g size memory owner
  obtain ⟨systemBeforeAllocate, allocateCall⟩ := (allocate_ok_iff ..).mp allocateRun
  obtain ⟨systemBeforeAssign, assignCall⟩ := (assign_ok_iff ..).mp assignRun
  refine ⟨initializedState assigned vault recipient keyA keyB keyC (buf + 88), ?_⟩
  apply (initialize_ok_iff ..).mpr
  refine ⟨initializerPdaState buf s recipient vault bump, allocated, assigned, pdaRun, keyMatch,
    systemBeforeAllocate, allocateCall, systemBeforeAssign, assignCall, assignedOwner, assignedSize, rfl⟩

end VaultV1.Proofs.Create
