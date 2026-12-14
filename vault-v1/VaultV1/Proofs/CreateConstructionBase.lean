import VaultV1.Proofs.CreateAssign

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Original serialized keys after the reserved vault area survive native
allocation, including the program and pinned System key. -/
theorem allocation_after_key (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (bump : UInt8)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (digestLength : (s.readBytes (AccountView.keyPtr vault) 32).length = 32)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (p : Ptr) (bound : p.toNat + 32 ≤ 2 ^ 64) (later : vault.toNat + 232 ≤ p.toNat) :
    readPubkey t p = readPubkey s p := by
  have above := g.vaultAbove
  have n80 := g.vaultOffset 80 (by decide)
  have n88 := g.vaultOffset 88 (by decide)
  simp only [UInt64.reduceToNat] at n80 n88
  apply readPubkey_eq_of_memEqRange bound
  intro x inside
  have lower := inside.1
  apply allocation_initial_frame buf s t recipient system vault pid bump g native digestLength run x (by omega)
  · change ¬ ((vault + 80).toNat ≤ x.toNat ∧ x.toNat < (vault + 80).toNat + 8); rw [n80]; omega
  · change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144); rw [n88]; omega

/-- The allocated state's baseline slot provenance remains the original table. -/
theorem allocation_baseline_slots (buf : Ptr) (s t : SvmState)
    (recipient system vault : AccountView) (bump : UInt8)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t) :
    t.cpiBaselineSlots = s.cpiBaselineSlots := by
  obtain ⟨_, call⟩ := (allocate_ok_iff ..).mp run
  have slots := (syscall_runtime_metadata call).2.1
  have aSlots := (allocation_configuration
    (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump)
      system vault (buf + 8) (buf + 96)).2.2.1
  have sSlots := (signing_configuration buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump).2.2.1
  exact slots.trans (aSlots.trans sSlots)

/-- The PDA-construction source bounds follow from the initializer serialization
geometry, rather than a successful search. -/
theorem InitializerGeometry.pda_sources {buf vault recipient system pid : Ptr}
    (g : InitializerGeometry buf vault recipient system pid) :
    ∀ p, p = AccountView.keyPtr recipient ∨ p = AccountView.keyPtr vault ∨ p = pid →
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint buf 264 p 32 := by
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨g.recipientBound, (g.source_after g.recipientBound g.recipientAfterVault).scratch⟩
  · exact ⟨g.source_vault.bound, g.source_vault.scratch⟩
  · exact ⟨g.programBound, (g.source_after g.programBound g.programAfterVault).scratch⟩

end VaultV1.Proofs.Create
