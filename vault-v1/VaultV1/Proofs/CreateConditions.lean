import VaultV1.Proofs.CreateConstruction
import VaultV1.Proofs.CreatePrefixSuccess

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Sufficient original-input conditions for constructive initialization. Each
field concerns the input serialization, native runtime configuration, or the
canonical address; none assumes execution or a desired final state. -/
structure InitializerInputs (buf : Ptr) (s : SvmState)
    (vault recipient system : AccountView) (pid : Ptr) (bump : UInt8) (originalSigner : Bool) : Prop where
  geometry : InitializerGeometry buf vault recipient system pid
  native : s.cpiHandler = defaultCpiHandler
  systemKey : SystemKey s system
  owner : memIsZero32 s.mem (AccountView.ownerPtr vault) = true
  empty : s.readU64 (vault + ABI.accDataLenOffset) = 0
  programNotSystem : readPubkey s pid ≠ Pubkey.zero
  programIdentity : s.readBytes pid 32 = s.callerProgramId
  programLength : s.callerProgramId.length = 32
  canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
    s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump)
  slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true)
  baselineGeometry : ∀ sl, sl ∈ s.cpiBaselineSlots → BaselineSlotGeometry s.mem sl.1
  baselineOrder : ∀ sl, sl ∈ s.cpiBaselineSlots → sl.1 = vault ∨ vault.toNat + 232 ≤ sl.1.toNat
  baselineConsistent : ∀ baseline, s.cpiBaselineMem = some baseline →
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = baseline x
  budget : s.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat

/-- Account-byte equality transports serialized variable-length slot bounds. -/
theorem baseline_geometry_frame {s t : SvmState} {p : Ptr}
    (g : BaselineSlotGeometry s.mem p)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    BaselineSlotGeometry t.mem p := by
  have bound := g.bound
  have above := g.above
  have off : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by change p.toNat + 80 < 2 ^ 64; omega)
  have word : t.readU64 (p + 80) = s.readU64 (p + 80) :=
    account_word_frame (by rw [off]; omega) (by rw [off]; omega) frame
  refine ⟨above, ?_⟩
  rw [memReadU64_eq_readU64, word]
  exact bound

/-- Runtime metadata and account-memory framing suffice to carry the original
initialization conditions through the actual rent/Squads prefix. -/
theorem InitializerInputs.frame {buf : Ptr} {s t : SvmState}
    {vault recipient system : AccountView} {pid : Ptr} {bump : UInt8} {originalSigner : Bool}
    (h : InitializerInputs buf s vault recipient system pid bump originalSigner)
    (same : SameRuntime s t)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    InitializerInputs buf t vault recipient system pid bump originalSigner := by
  have state := sameRuntime_state same
  have handler := congrArg SvmState.cpiHandler state
  have caller := congrArg SvmState.callerProgramId state
  have slots := congrArg SvmState.callerSlotPrivileges state
  have baseline := congrArg SvmState.cpiBaselineMem state
  have baselineSlots := congrArg SvmState.cpiBaselineSlots state
  have allocation := congrArg SvmState.txDataAllocated state
  have g := h.geometry
  have vb := g.vaultBound
  have va := g.vaultAbove
  have n8 := g.vaultOffset 8 (by decide)
  have n40 := g.vaultOffset 40 (by decide)
  have n80 := g.vaultOffset 80 (by decide)
  simp only [UInt64.reduceToNat] at n8 n40 n80
  have bytes (p : Ptr) (above : ACC_MEM_LO.toNat ≤ p.toNat) (bound : p.toNat + 32 ≤ 2 ^ 64) :
      t.readBytes p 32 = s.readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ bound
    intro x lo _
    exact frame x (Nat.le_trans above lo)
  have recipientBytes := bytes (AccountView.keyPtr recipient) g.recipientAbove g.recipientBound
  have vaultBytes := bytes (AccountView.keyPtr vault)
    (by change ACC_MEM_LO.toNat ≤ (vault + 8).toNat; rw [n8]; omega) g.source_vault.bound
  have programBytes := bytes pid g.programAbove g.programBound
  refine {
    geometry := g
    native := handler.trans h.native
    systemKey := ?_
    owner := ?_
    empty := ?_
    programNotSystem := ?_
    programIdentity := programBytes.trans (h.programIdentity.trans caller.symm)
    programLength := by rw [caller]; exact h.programLength
    canonical := ?_
    slot := by rw [slots]; exact h.slot
    baselineGeometry := ?_
    baselineOrder := by rw [baselineSlots]; exact h.baselineOrder
    baselineConsistent := ?_
    budget := by rw [allocation]; exact h.budget }
  · rw [systemKey_iff_zero, account_key_frame g.systemAbove g.systemBound frame]
    exact (systemKey_iff_zero s system).mp h.systemKey
  · rw [memIsZero32_iff_readPubkey, account_key_frame
      (by change ACC_MEM_LO.toNat ≤ (vault + 40).toNat; rw [n40]; omega)
      (by change (vault + 40).toNat + 32 ≤ 2 ^ 64; rw [n40]; omega) frame]
    exact (memIsZero32_iff_readPubkey s _).mp h.owner
  · exact (account_word_frame
      (by change ACC_MEM_LO.toNat ≤ (vault + 80).toNat; rw [n80]; omega)
      (by change (vault + 80).toNat + 8 ≤ 2 ^ 64; rw [n80]; omega) frame).trans h.empty
  · rw [account_key_frame g.programAbove g.programBound frame]; exact h.programNotSystem
  · rw [recipientBytes, vaultBytes, caller]; exact h.canonical
  · intro sl member
    rw [baselineSlots] at member
    exact baseline_geometry_frame (h.baselineGeometry sl member) frame
  · intro base eq x above
    rw [baseline] at eq
    exact (frame x above).trans (h.baselineConsistent base eq x above)

end VaultV1.Proofs.Create
