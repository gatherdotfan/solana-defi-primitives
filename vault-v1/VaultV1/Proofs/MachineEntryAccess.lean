import VaultV1.Proofs.MachineSysvarAccess
import VaultV1.Proofs.MachineCursorAccess
import VaultV1.Proofs.MachineSlotAccess
import VaultV1.Proofs.MachineTrailerAccess
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineEntryAccess
open ArtifactMachine MachineDynamicAccess

/-- Exhaustive classification of every ordinary entry load/store. Each arm has
its own actual-reachability proof; this checker only selects that proof. -/
def classified (s : Stmt) : Bool :=
  !isDynamicAccess s || MachineInputAccess.basedOnInput s || MachineCursorAccess.basedOnCursor s ||
  MachineSlotAccess.basedOnSlot s || MachineTrailerAccess.basedOnTrailer s ||
  MachineU16Access.selected s || MachineConfigAccess.selected s || MachineSysvarAccess.selected s

theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all classified) = true := by decide +kernel

/-- Every actual reachable entry ordinary memory access is in account memory.
All 95 sites are covered by the checked classification. Pointer values,
account lengths, branch facts and derived offsets follow from actual Reach;
there is no caller-supplied per-site safety or successful-parser premise. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env) :
    DynamicAccountBounds ir s := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
    · exact func
    · omega
  obtain ⟨b, member, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  rw [func] at member
  have statement : s ∈ b.stmts.toList := by rw [equation]; simp
  have classes := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s statement
  simp only [classified, Bool.or_eq_true, Bool.not_eq_true'] at classes
  have inputRoom : x.ptr.toNat + 240 ≤ 2 ^ 64 := by
    unfold MachineWideHeadroom.Headroom at headroom
    omega
  have narrowRoom : MachineSerializedHeadroom.Headroom x.ptr specs := by
    unfold MachineWideHeadroom.Headroom at headroom
    unfold MachineSerializedHeadroom.Headroom
    omega
  rcases classes with ((((((ordinary | input) | cursor) | slot) | trailer) | u16) | config) | sysvar
  · cases s <;> simp only [isDynamicAccess, Bool.true_eq_false] at ordinary
    all_goals trivial
  · exact MachineInputAccess.reached_bounds reach input layout.aboveAccLo inputRoom
  · exact MachineCursorAccess.reached_bounds layout reach cursor
  · exact MachineSlotAccess.reached_bounds layout narrowRoom reach slot
  · exact MachineTrailerAccess.reached_bounds layout reach trailer
  · exact MachineU16Access.reached_bounds layout headroom reach u16
  · exact MachineConfigAccess.reached_bounds layout narrowRoom reach config
  · exact MachineSysvarAccess.reached_bounds layout reach sysvar

/-- The exhaustive account-region result combines with the separately proved
55 stack accesses to discharge memory/spill disjointness for every reached
entry statement, including paths that eventually reject. -/
theorem reached_access {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env) :
    stmtMemDisjointFromSpills (MachineFrameGeometry.privateRegion x.initStackSp) ir s :=
  MachineDynamicAccess.reached_access reach room below (reached_bounds layout headroom reach)

/-- For authentic SDK transaction serialization, authoritative account-size
and account-count limits supply the only extra finite headroom premise. -/
theorem serialized_reached_bounds (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {x : LowerObservation.Input} {ixLen f fc saved ir env s rest}
    (base : x.ptr = ACC_MEM_LO)
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr (txAccSpecs c metas signers) ixLen)
    (bounded : ChainDataBounded c) (count : metas.length ≤ MAX_TX_ACCOUNTS)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env) :
    DynamicAccountBounds ir s := by
  apply reached_bounds layout _ reach
  rw [base]
  exact MachineWideHeadroom.authentic c metas signers bounded count

end VaultV1.Proofs.MachineEntryAccess
