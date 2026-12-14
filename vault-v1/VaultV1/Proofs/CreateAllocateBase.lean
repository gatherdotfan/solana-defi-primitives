import VaultV1.Proofs.CreateGenesis

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Initializer workspace and account geometry. These are bounds on the input
serialization, independent of any instruction result. -/
structure InitializerGeometry (buf vault recipient system programId : Ptr) : Prop where
  nonzero : buf ≠ 0
  aligned : (buf + 8).toNat % 8 = 0
  scratchBelow : buf.toNat + 264 < ACC_MEM_LO.toNat
  vaultAbove : ACC_MEM_LO.toNat ≤ vault.toNat
  vaultBound : vault.toNat + 232 < 2 ^ 64
  recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat
  recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64
  recipientAfterVault : vault.toNat + 232 ≤ (AccountView.keyPtr recipient).toNat
  systemAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr system).toNat
  systemBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64
  systemAfterVault : vault.toNat + 232 ≤ (AccountView.keyPtr system).toNat
  programAbove : ACC_MEM_LO.toNat ≤ programId.toNat
  programBound : programId.toNat + 32 ≤ 2 ^ 64
  programAfterVault : vault.toNat + 232 ≤ programId.toNat

theorem InitializerGeometry.scratchBound {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) : buf.toNat + 264 < 2 ^ 64 := by
  have upper : ACC_MEM_LO.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have below := g.scratchBelow
  omega

theorem InitializerGeometry.vaultOffset {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) (off : Ptr) (small : off.toNat ≤ 232) :
    (vault + off).toNat = vault.toNat + off.toNat :=
  u64_add_toNat_noWrap (by have bound := g.vaultBound; omega)

theorem InitializerGeometry.scratchOffset {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) (off : Ptr) (small : off.toNat ≤ 264) :
    (buf + off).toNat = buf.toNat + off.toNat :=
  u64_add_toNat_noWrap (by have bound := g.scratchBound; omega)

/-- Every account-memory byte survives actual seed/PDA preparation. -/
theorem signing_account_frame (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) (below : buf.toNat + 264 < ACC_MEM_LO.toNat)
    (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat) :
    (signingState buf s recipient digest bump).mem x = s.mem x := by
  have outside : ¬ inSpan buf 264 x := by change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 264); omega
  have n56 : (buf + 56).toNat = buf.toNat + 56 :=
    u64_add_toNat_noWrap (by change buf.toNat + 56 < 2 ^ 64; omega)
  have n88 : (buf + 88).toNat = buf.toNat + 88 :=
    u64_add_toNat_noWrap (by change buf.toNat + 88 < 2 ^ 64; omega)
  unfold signingState
  rw [signed_seed_frame _ buf x bound outside,
    SvmState.writeBytes_mem_outside _ (buf + 56) digest x
      (by rw [length, n56]; omega) (by rw [length, n56]; omega),
    mem_writeU8_ne _ (buf + 88) x bump (by intro eq; subst x; omega)]
  exact seed_frame buf s recipient x (by omega)
    (by change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40); omega)

/-- The complete Allocate marshalling stage also leaves account memory intact. -/
theorem allocation_account_frame (buf : Ptr) (s : SvmState) (recipient system vault : AccountView)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (bound : buf.toNat + 264 < 2 ^ 64) (below : buf.toNat + 264 < ACC_MEM_LO.toNat)
    (x : Ptr) (above : ACC_MEM_LO.toNat ≤ x.toNat) :
    (allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96)).mem x = s.mem x := by
  have n96 : (buf + 96).toNat = buf.toNat + 96 :=
    u64_add_toNat_noWrap (by change buf.toNat + 96 < 2 ^ 64; omega)
  rw [allocation_scratch_frame _ system vault (buf + 8) (buf + 96) x
    (by rw [n96]; omega) (by change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168); rw [n96]; omega)]
  exact signing_account_frame buf s recipient digest bump length bound below x above

theorem account_word_frame {before after : SvmState} {p : Ptr}
    (above : ACC_MEM_LO.toNat ≤ p.toNat) (bound : p.toNat + 8 ≤ 2 ^ 64)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → after.mem x = before.mem x) :
    after.readU64 p = before.readU64 p := by
  apply readU64_eq_of_memEqRange bound
  intro x inside
  exact frame x (Nat.le_trans above inside.1)

theorem account_key_frame {before after : SvmState} {p : Ptr}
    (above : ACC_MEM_LO.toNat ≤ p.toNat) (bound : p.toNat + 32 ≤ 2 ^ 64)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → after.mem x = before.mem x) :
    readPubkey after p = readPubkey before p := by
  apply readPubkey_eq_of_memEqRange bound
  intro x inside
  exact frame x (Nat.le_trans above inside.1)

/-- The actual singleton account-info pointer image implies every native
allocation writeback separation condition. -/
theorem allocation_execution_geometry {buf vault recipient system programId : Ptr}
    (g : InitializerGeometry buf vault recipient system programId) (info : CpiAccountInfo)
    (infoPtr : info.infoPtr = buf + 96 + 56)
    (lamportsPtr : info.lamportsPtr = vault + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = AccountView.dataPtr vault) : AllocateExecutionGeometry info := by
  have v72 := g.vaultOffset 72 (by decide)
  have v80 := g.vaultOffset 80 (by decide)
  have v88 := g.vaultOffset 88 (by decide)
  have b168 := g.scratchOffset 168 (by decide)
  simp only [UInt64.reduceToNat] at v72 v80 v88 b168
  have ip : info.infoPtr + 16 = buf + 168 := by rw [infoPtr]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have bp : info.lamportsPtr = vault + 72 := lamportsPtr
  have dp : info.dataPtr = vault + 88 := dataPtr
  have below := g.scratchBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  refine {
    infoBound := ?_, lengthBound := ?_, dataBound := ?_, lengthsSeparate := ?_
    infoDataSeparate := ?_, lengthDataSeparate := ?_, balanceBound := ?_
    balanceInfo := ?_, balanceLength := ?_, balanceData := ?_ }
  all_goals
    simp only [ip, bp, dp, UInt64.add_assoc, UInt64.reduceAdd, v72, v80, v88, b168, spansDisjoint, UInt64.reduceToNat]
    omega

/-- Pure byte writes preserve every runtime metadata field. -/
theorem bytes_only_mem (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    s.writeBytes p bytes = { s with mem := (s.writeBytes p bytes).mem } := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 p b) (p + 1)

theorem signing_only_mem (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) :
    signingState buf s recipient digest bump = { s with mem := (signingState buf s recipient digest bump).mem } := by
  unfold signingState signedSeedState
  rw [bytes_only_mem]
  rfl

theorem allocation_only_mem (s : SvmState) (system vault seeds buffer : Ptr) :
    allocationState s system vault seeds buffer =
      { s with mem := (allocationState s system vault seeds buffer).mem } := rfl

theorem assignment_only_mem (s : SvmState) (system vault pid seeds buffer : Ptr) :
    assignmentState s system vault pid seeds buffer =
      { s with mem := (assignmentState s system vault pid seeds buffer).mem } := by
  unfold assignmentState instructionState infoState metaState signerState copied
  rfl

theorem systemKey_iff_zero (s : SvmState) (system : AccountView) :
    SystemKey s system ↔ readPubkey s (AccountView.keyPtr system) = Pubkey.zero := by
  simp [SystemKey, readPubkey, Pubkey.zero, Pubkey.mk.injEq, UInt64.add_zero]

theorem signing_configuration (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) :
    let t := signingState buf s recipient digest bump
    t.cpiHandler = s.cpiHandler ∧ t.cpiBaselineMem = s.cpiBaselineMem ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots ∧ t.txDataAllocated = s.txDataAllocated := by
  have h := signing_only_mem buf s recipient digest bump
  have h1 := congrArg SvmState.cpiHandler h
  have h2 := congrArg SvmState.cpiBaselineMem h
  have h3 := congrArg SvmState.cpiBaselineSlots h
  have h4 := congrArg SvmState.txDataAllocated h
  exact ⟨h1, h2, h3, h4⟩

theorem allocation_configuration (s : SvmState) (system vault seeds buffer : Ptr) :
    let t := allocationState s system vault seeds buffer
    t.cpiHandler = s.cpiHandler ∧ t.cpiBaselineMem = s.cpiBaselineMem ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots ∧ t.txDataAllocated = s.txDataAllocated :=
  ⟨rfl, rfl, rfl, rfl⟩

end VaultV1.Proofs.Create
