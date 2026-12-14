import VaultV1.Proofs.CreateWriteback
import LeanSVM.Verify.AgaveAuto

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The extra balance separation used by runtime conservation checks. -/
structure AllocateExecutionGeometry (acc : CpiAccountInfo) : Prop extends AllocateGeometry acc where
  balanceBound : acc.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  balanceInfo : spansDisjoint (acc.infoPtr + 16) 8 acc.lamportsPtr 8
  balanceLength : spansDisjoint (acc.lamportsPtr + 8) 8 acc.lamportsPtr 8
  balanceData : spansDisjoint acc.dataPtr 144 acc.lamportsPtr 8

private theorem system_owned (s : SvmState) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (system : isSystemProgInv s.mem inv) (owner : memIsZero32 s.mem acc.ownerPtr = true) :
    memEq32 s.mem acc.ownerPtr inv.progKeyPtr = true := by
  apply (memEq32_iff_readPubkey s _ _).mpr
  exact ((memIsZero32_iff_readPubkey s _).mp owner).trans
    ((memIsZero32_iff_readPubkey s _).mp system).symm

/-- Forward Allocate syscall bridge. Native handler behavior, proposed lengths,
growth, conservation, and exact writeback are derived here. The remaining
admission and baseline facts concern input runtime consistency, not desired
post-state properties or assumed successful syscalls. -/
theorem allocate_syscall_succeeds (s : SvmState) (buffer : Ptr) (acc : CpiAccountInfo)
    (bound : buffer.toNat + 168 < 2 ^ 64) (nonzero : buffer ≠ 0)
    (native : s.cpiHandler = defaultCpiHandler)
    (system : isSystemProgInv s.mem (invocation s buffer))
    (length : (invocation s buffer).dataLen = 12)
    (opcode : memReadU32 s.mem (invocation s buffer).dataPtr = 8)
    (accounts : (invocation s buffer).infos = [acc])
    (signer : cpiCalleeIsSigner s.mem (invocation s buffer) 0 acc = true)
    (writable : cpiCalleeIsWritable s.mem (invocation s buffer) 0 acc = true)
    (empty : acc.dataLen = 0) (owner : memIsZero32 s.mem acc.ownerPtr = true)
    (size : memReadU64 s.mem ((invocation s buffer).dataPtr + 4) = 144)
    (originalLength : memReadU64 s.mem (acc.lamportsPtr + 8) = 0)
    (geometry : AllocateExecutionGeometry acc)
    (admission : cpiPrivilegesValid s.mem (invocation s buffer) = true)
    (pinned : cpiAccountInfosValid (invocation s buffer) = true)
    (baseline : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true)
    (budget : s.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat) :
    ∃ t, sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .ok 0 t ∧
      t.mem = allocationProposal s.mem acc := by
  let inv := invocation s buffer
  have owned := system_owned s inv acc system owner
  have metaWrite := cpiMetaAllowsWrite_of_calleeWritable s.mem inv 0 acc writable
  have callee : s.cpiHandler s.mem inv = (0, allocationProposal s.mem acc) := by
    rw [native]
    exact native_allocate_succeeds s.mem inv acc [] system length opcode accounts signer writable empty owner size budget
  have growth := allocation_growth s.mem inv acc accounts geometry.toAllocateGeometry empty metaWrite owned
  have noWrap : s.txDataAllocated.toNat + (144 : UInt64).toNat < 2 ^ 64 := by
    change s.txDataAllocated.toNat + 144 < 2 ^ 64
    have upper : MAX_TX_DATA_ALLOC.toNat < 2 ^ 64 := UInt64.toNat_lt _
    omega
  have sum := u64_add_toNat_noWrap noWrap
  have runtimeBudget : s.txDataAllocated ≤ s.txDataAllocated + 144 ∧
      s.txDataAllocated + 144 ≤ MAX_TX_DATA_ALLOC := by
    constructor <;> rw [UInt64.le_iff_toNat_le, sum]
    · omega
    · exact budget
  have infosNonzero : buffer + 56 ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [u64_add_toNat_noWrap (by change buffer.toNat + 56 < 2 ^ 64; omega)] at natEq
    change buffer.toNat + 56 = 0 at natEq
    omega
  obtain ⟨t, run⟩ := AgaveAuto.invoke_ok (s := s) (ip := buffer) (ap := buffer + 56)
    (al := 1) (sp := buffer + 152) (sl := 1) nonzero (fun _ => infosNonzero) (by decide)
    admission pinned (allocation_data_lengths_valid s.mem inv acc accounts geometry.toAllocateGeometry empty originalLength)
    baseline callee (fun _ => allocation_committed_writeback s.mem inv acc accounts geometry.toAllocateGeometry empty
      geometry.balanceBound geometry.balanceInfo geometry.balanceLength geometry.balanceData)
    (by change s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem (allocationProposal s.mem acc) inv inv.infos ∧
          s.txDataAllocated + cpiTotalDataIncrease s.mem (allocationProposal s.mem acc) inv inv.infos ≤ MAX_TX_DATA_ALLOC
        rw [growth]; exact runtimeBudget)
  obtain ⟨_, _, _, proposed, call, _, _, _, _, frame, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ run
  have proposalEq : proposed = allocationProposal s.mem acc := congrArg Prod.snd (call.symm.trans callee)
  refine ⟨t, run, funext fun x => ?_⟩
  rw [frame, proposalEq]
  exact allocation_writeback_exact s.mem inv acc accounts _ geometry.toAllocateGeometry empty metaWrite owned x


structure AssignExecutionGeometry (acc : CpiAccountInfo) : Prop where
  ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64
  infoBound : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  lengthBound : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64
  balanceBound : acc.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  ownerInfo : spansDisjoint acc.ownerPtr 32 (acc.infoPtr + 16) 8
  ownerLength : spansDisjoint acc.ownerPtr 32 (acc.lamportsPtr + 8) 8
  ownerBalance : spansDisjoint acc.ownerPtr 32 acc.lamportsPtr 8

/-- Forward Assign syscall bridge with exact native owner-copy effect. It
constructs all proposal validation checks from input geometry and allocated
zero data; neither syscall success nor resulting ownership is assumed. -/
theorem assign_syscall_succeeds (s : SvmState) (buffer : Ptr) (acc : CpiAccountInfo)
    (bound : buffer.toNat + 168 < 2 ^ 64) (nonzero : buffer ≠ 0)
    (native : s.cpiHandler = defaultCpiHandler)
    (system : isSystemProgInv s.mem (invocation s buffer))
    (length : (invocation s buffer).dataLen = 36)
    (opcode : memReadU32 s.mem (invocation s buffer).dataPtr = 1)
    (accounts : (invocation s buffer).infos = [acc])
    (signer : cpiCalleeIsSigner s.mem (invocation s buffer) 0 acc = true)
    (writable : cpiCalleeIsWritable s.mem (invocation s buffer) 0 acc = true)
    (size : acc.dataLen = 144) (owner : memIsZero32 s.mem acc.ownerPtr = true)
    (zeroData : memAllZero s.mem acc.dataPtr acc.dataLen.toNat = true)
    (different : memEq32 s.mem acc.ownerPtr ((invocation s buffer).dataPtr + 4) = false)
    (originalInfo : memReadU64 s.mem (acc.infoPtr + 16) = 144)
    (originalLength : memReadU64 s.mem (acc.lamportsPtr + 8) = 144)
    (geometry : AssignExecutionGeometry acc)
    (admission : cpiPrivilegesValid s.mem (invocation s buffer) = true)
    (pinned : cpiAccountInfosValid (invocation s buffer) = true)
    (baseline : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .ok 0 t ∧
      t.mem = assignmentProposal s.mem acc ((invocation s buffer).dataPtr + 4) := by
  let inv := invocation s buffer
  let newOwner := inv.dataPtr + 4
  have owned := system_owned s inv acc system owner
  have metaWrite := cpiMetaAllowsWrite_of_calleeWritable s.mem inv 0 acc writable
  have callee : s.cpiHandler s.mem inv = (0, assignmentProposal s.mem acc newOwner) := by
    rw [native]
    exact native_assign_succeeds s.mem inv acc [] system length opcode accounts signer writable owner zeroData different
  have growth := assignment_growth s.mem inv acc accounts newOwner geometry.ownerBound geometry.infoBound
    geometry.ownerInfo (originalInfo.trans size.symm)
  have infosNonzero : buffer + 56 ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [u64_add_toNat_noWrap (by change buffer.toNat + 56 < 2 ^ 64; omega)] at natEq
    change buffer.toNat + 56 = 0 at natEq
    omega
  obtain ⟨t, run⟩ := AgaveAuto.invoke_ok (s := s) (ip := buffer) (ap := buffer + 56)
    (al := 1) (sp := buffer + 152) (sl := 1) nonzero (fun _ => infosNonzero) (by decide)
    admission pinned (assignment_data_lengths_valid s.mem inv acc accounts newOwner geometry.ownerBound
      geometry.infoBound geometry.lengthBound geometry.ownerInfo geometry.ownerLength size originalInfo originalLength)
    baseline callee (fun _ => assignment_committed_writeback s.mem inv acc accounts newOwner
      geometry.ownerBound geometry.balanceBound geometry.ownerBalance owned)
    (by change s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem (assignmentProposal s.mem acc newOwner) inv inv.infos ∧
          s.txDataAllocated + cpiTotalDataIncrease s.mem (assignmentProposal s.mem acc newOwner) inv inv.infos ≤ MAX_TX_DATA_ALLOC
        rw [growth, UInt64.add_zero]; exact ⟨UInt64.le_refl _, budget⟩)
  obtain ⟨_, _, _, proposed, call, _, _, _, _, frame, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ run
  have proposalEq : proposed = assignmentProposal s.mem acc newOwner := congrArg Prod.snd (call.symm.trans callee)
  refine ⟨t, run, funext fun x => ?_⟩
  rw [frame, proposalEq]
  exact assignment_writeback_exact s.mem inv acc accounts newOwner _ geometry.ownerBound metaWrite owned x

/-- Successful runtime invocation preserves authenticated slot privileges,
refreshes an installed account baseline, and enforces the transaction budget. -/
theorem syscall_runtime_metadata {ip ap al sp sl : Ptr} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok 0 t) :
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.cpiBaselineSlots = s.cpiBaselineSlots ∧
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
    t.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · rename_i budgetOK
                cases run
                refine ⟨rfl, rfl, rfl, ?_⟩
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at budgetOK
                exact UInt64.not_lt.mp budgetOK.2

end VaultV1.Proofs.Create
