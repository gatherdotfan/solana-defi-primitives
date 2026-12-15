import VaultV1.Proofs.MachineSeedMarshallingFrame

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineSignerSeedsReach
open ArtifactMachine MachineFrameGeometry MachinePdaDescriptors
set_option maxRecDepth 4096

def phase (bid : BlockId) : Bool := [300,302,304,306,311].contains bid

def count (bid : BlockId) : Nat := if bid == 300 || bid == 302 then 2 else 3

def Good (x : LowerObservation.Input) (bid : BlockId) (ir : IRState) (env : SvmMeta) : Prop :=
  RefBytesVisible (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 256) (count bid)

def checkEdge (b : Block) : Bool := b.term.succs.toList.all fun target =>
  if target == 300 then b.id == 298
  else if target == 302 then b.id == 300
  else if target == 304 then b.id == 302
  else if target == 306 then b.id == 304
  else if target == 311 then b.id == 306 else true

theorem checked : program.entry.blocks.toList.all checkEdge = true := by decide +kernel

private theorem incoming (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (edge : target ∈ b.term.succs.toList) :
    (target = 300 → b.id = 298) ∧ (target = 302 → b.id = 300) ∧
    (target = 304 → b.id = 302) ∧ (target = 306 → b.id = 304) ∧ (target = 311 → b.id = 306) := by
  have atBlock := List.all_eq_true.mp checked b member
  have atEdge := List.all_eq_true.mp atBlock target edge
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro eq <;> subst target <;> simpa [checkEdge] using atEdge

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have selected := List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using selected

private theorem successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

private theorem bind_good (x : LowerObservation.Input) (bid : BlockId) (ir : IRState)
    (env : SvmMeta) (params args : Array VReg) (good : Good x bid ir env) :
    Good x bid (LowerProofs.bindBlockParams params args ir) env := by
  simpa only [Good, LowerProofs.bindBlockParams, bindParallelVals_mem] using good

/-- The signer-table invariant follows the actual creation control flow from
PDA output through the guard, marshalling helpers, native Allocate and Assign. -/
theorem blocks {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : MachineAssignLengthReach.NativeCalls x)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
    | .block bid => phase bid = true → Good x bid ir env
    | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (by simp [phase])
  | body | plain | syscall | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | @jump f fc d saved bid ir env b fuel post final tgt args tb previous found run branch target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func,_,_,_,_⟩ | ⟨_,_,depthOne,_,_,_⟩
        · exact func
        · omega
      subst f
      apply Or.inr
      intro active
      have member := List.mem_of_find?_eq_some found
      have edge := incoming b member tgt (successor branch)
      have atTarget (good : Good x tgt post final) : Good x tgt (LowerProofs.bindBlockParams tb.params args post) final :=
        bind_good x tgt post final tb.params args good
      have selected : tgt = 300 ∨ tgt = 302 ∨ tgt = 304 ∨ tgt = 306 ∨ tgt = 311 := by
        simpa [phase] using active
      rcases selected with rfl | rfl | rfl | rfl | rfl
      · have id : bid = 298 := (found_id found).symm.trans (edge.1 rfl)
        subst bid
        rw [MachineSeedPreparation.actual_vault] at found
        cases found
        exact atTarget (MachineSeedPreparation.pda_output layout headroom room stackLow previous run)
      · have id : bid = 300 := (found_id found).symm.trans (edge.2.1 rfl)
        subst bid
        have prior := (ih.resolve_left (by simp)) (by decide)
        have memory := MachineSeedPreparation.readonly_memory member (Or.inl (edge.2.1 rfl)) run
        apply atTarget
        simpa [Good,count,RefBytesVisible,svmState_readU64_eq_loadBytes,SvmState.ofMemMeta,memory] using prior
      · have id : bid = 302 := (found_id found).symm.trans (edge.2.2.1 rfl)
        subst bid
        have prior := (ih.resolve_left (by simp)) (by decide)
        rw [MachineCpiSystemGuard.actual_allocate] at found
        cases found
        exact atTarget (MachineSeedGuard.output room previous prior run)
      · have id : bid = 304 := (found_id found).symm.trans (edge.2.2.2.1 rfl)
        subst bid
        have prior := (ih.resolve_left (by simp)) (by decide)
        rw [MachineCpiRouteCertificate.actual_allocate] at found
        cases found
        have frame := MachineSeedMarshallingFrame.allocate_block layout headroom room stackLow hosts previous run
        exact atTarget (MachineSeedVisibilityFrame.three _ room (SvmState.ofMemMeta ir.mem env)
          (SvmState.ofMemMeta post.mem final) frame prior)
      · have id : bid = 306 := (found_id found).symm.trans (edge.2.2.2.2 rfl)
        subst bid
        have prior := (ih.resolve_left (by simp)) (by decide)
        have memory := MachineSeedPreparation.readonly_memory member (Or.inr (edge.2.2.2.2 rfl)) run
        apply atTarget
        simpa [Good,count,RefBytesVisible,svmState_readU64_eq_loadBytes,SvmState.ofMemMeta,memory] using prior
    · exact Or.inl zero

/-- All three live seed references at either actual native call are outside
compiler-private memory. No descriptor values or source-state image are assumed. -/
theorem at_call {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : MachineAssignLengthReach.NativeCalls x)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    SlicesVisible (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env)
      (x.initStackSp - 256) 3 := by
  apply MachineSeedVisibilityFrame.slices _ room
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨start,host,_,_,origin,run⟩ |
      ⟨start,host,_,_,origin,run⟩
  · have prior := (blocks layout headroom room stackLow hosts origin).resolve_left (by simp)
    have frame := MachineSeedMarshallingFrame.allocate_prefix room origin run
    exact MachineSeedVisibilityFrame.three _ room (SvmState.ofMemMeta start.mem host)
      (SvmState.ofMemMeta ir.mem env) frame (prior (by decide))
  · have prior := (blocks layout headroom room stackLow hosts origin).resolve_left (by simp)
    have frame := MachineSeedMarshallingFrame.assign_prefix room origin run
    exact MachineSeedVisibilityFrame.three _ room (SvmState.ofMemMeta start.mem host)
      (SvmState.ofMemMeta ir.mem env) frame (prior (by decide))

end VaultV1.Proofs.MachineSignerSeedsReach
