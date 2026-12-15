import VaultV1.Proofs.MachineCpiNativeInputsReach
import VaultV1.Proofs.MachineCpiReadFootprint

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiReadFootprintReach
open ArtifactMachine MachineFrameGeometry MachineCpiInputs
open LeanSVM.Compiler.LowerSyscallFraming
set_option maxRecDepth 4096

/-- Writeback readers depend on the marshalled account pointers, not the signer
seed contents. All five reader windows follow from the authentic geometry. -/
theorem marshaled_windows (sp buffer vault system : Ptr) (s : SvmState) (len : UInt64)
    (g : Geometry sp buffer vault system) :
    let u := Create.instructionState (Create.infoState (Create.metaState s buffer vault) buffer vault) buffer system len
    CompilerCpiWindows.Visible (privateRegion sp) (Create.invocation u buffer) := by
  let u := Create.instructionState (Create.infoState (Create.metaState s buffer vault) buffer vault) buffer system len
  obtain ⟨_, _, _, info, infos, _, lam, _, own⟩ :=
    Create.marshaled_accounts s system vault buffer len g.bufferBound
  have ip := (Create.marshaled_info_length s system vault buffer len g.bufferBound info infos).1
  have program := MachineCpiInputs.program_pointer (Create.infoState (Create.metaState s buffer vault) buffer vault) buffer system len g.bufferBound
  have only (i : CpiAccountInfo) (member : i ∈ (Create.invocation u buffer).infos) : i = info := by
    rw [infos] at member
    exact List.mem_singleton.mp member
  constructor
  · rw [program]
    exact MachineCpiVisibility.key_of_offsets _ _ (MachineCpiVisibility.account_offsets sp _ 32 g.room g.stackLow g.systemAbove g.systemBound)
  · intro i member; rw [only i member, own]
    exact MachineCpiVisibility.key_of_offsets _ _ (g.account 40 32 (by decide))
  · intro i member; rw [only i member, lam]
    exact MachineCpiVisibility.word_of_offsets _ _ (g.account 72 8 (by decide))
  · intro i member; rw [only i member, ip]
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using MachineCpiVisibility.word_of_offsets _ _ (g.scratch 72 8 (by decide))
  · intro i member; rw [only i member, lam]
    simpa only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using MachineCpiVisibility.word_of_offsets _ _ (g.account 80 8 (by decide))

private theorem exact_state (ir : IRState) (env host : SvmMeta) (source : SvmState)
    (memory : ir.mem = source.mem) (metadata : source.toMeta = host) (same : env = host) :
    SvmState.ofMemMeta ir.mem env = source := by
  calc
    SvmState.ofMemMeta ir.mem env = SvmState.ofMemMeta source.mem env :=
      congrArg (fun mem => SvmState.ofMemMeta mem env) memory
    _ = SvmState.ofMemMeta source.mem source.toMeta :=
      congrArg (SvmState.ofMemMeta source.mem) (same.trans metadata.symm)
    _ = source := SvmState.ofMemMeta_toMeta source

/-- Actual reached native calls satisfy all writeback-reader windows. -/
theorem windows {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    CompilerCpiWindows.Visible (privateRegion x.initStackSp)
      (Create.invocation (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 168)) := by
  rcases MachineCpiPrefixReach.reached_source_image reach with
    ⟨start,host,origin,memory,metadata⟩ | ⟨start,host,origin,memory,metadata⟩
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inl rfl) origin
    let source := Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)
    have state : SvmState.ofMemMeta ir.mem env = source := exact_state ir env host source memory rfl metadata
    rw [state]
    exact marshaled_windows _ _ _ _ _ _ g
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inr rfl) origin
    let source := Create.assignmentState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 212) (start.vregs 534) (x.initStackSp - 168)
    have state : SvmState.ofMemMeta ir.mem env = source := exact_state ir env host source memory (by simp only [source, Create.assignmentState, Create.copied]; rfl) metadata
    rw [state]
    exact marshaled_windows _ _ _ _ _ _ g

/-- Actual reached native calls satisfy all privilege reads once the nested signer seeds are visible. -/
theorem privileges_of_groups {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (groups : CompilerCpiDecoding.GroupsVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) ((x.initStackSp - 168) + 152) 1) :
    CompilerCpiPrivileges.Visible (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env)
      (Create.invocation (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 168)) := by
  rcases MachineCpiPrefixReach.reached_source_image reach with
    ⟨start,host,origin,memory,metadata⟩ | ⟨start,host,origin,memory,metadata⟩
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inl rfl) origin
    let source := Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)
    have state : SvmState.ofMemMeta ir.mem env = source := exact_state ir env host source memory rfl metadata
    rw [state] at groups ⊢
    exact (MachineCpiReadFootprint.marshaled _ _ _ _ _ _ g groups).1
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inr rfl) origin
    let source := Create.assignmentState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 212) (start.vregs 534) (x.initStackSp - 168)
    have state : SvmState.ofMemMeta ir.mem env = source := exact_state ir env host source memory (by simp only [source, Create.assignmentState, Create.copied]; rfl) metadata
    rw [state] at groups ⊢
    exact (MachineCpiReadFootprint.marshaled _ _ _ _ _ _ g groups).1

end VaultV1.Proofs.MachineCpiReadFootprintReach
