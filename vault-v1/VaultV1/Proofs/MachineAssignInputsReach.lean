import VaultV1.Proofs.MachineAssignLengthReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineAssignInputsReach
open ArtifactMachine MachineFrameGeometry
set_option maxRecDepth 4096

/-- Assign's full native input relation follows from the actual preceding
Allocate writeback, read-only guard, and exact marshalling execution. -/
theorem inputs {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : MachineAssignLengthReach.NativeCalls x)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall (some 591) "sol_invoke_signed_c" args :: rest)) ir env) :
    CompilerNativeCpi.Inputs (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env)
      (Create.invocation (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 168)) := by
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨_,_,impossible,_⟩ |
      ⟨start,host,_,_,origin,run⟩
  · cases impossible
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inr rfl) origin
    have pin := MachineCpiSystemGuard.at_block (Or.inr rfl) origin
    have length : LeanSVM.Compiler.Proofs.loadBytes start.mem
        (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144 := by
      rcases MachineAssignLengthReach.reached layout headroom room stackLow hosts origin with impossible | result
      · exact False.elim (impossible rfl)
      · exact result (Or.inr rfl)
    have size : ((SvmState.ofMemMeta start.mem host).readU64
        (accPtr x.ptr [] 0 + ABI.accDataLenOffset)).toNat ≤ 144 := by
      rw [svmState_readU64_eq_loadBytes]
      change (LeanSVM.Compiler.Proofs.loadBytes start.mem _ .b8).toNat ≤ 144
      rw [length]
      decide
    have image := MachineCpiMarshallingReach.assign_from_reached_block origin 0 ir env run
    let source := Create.assignmentState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 212) (start.vregs 534) (x.initStackSp - 168)
    have metadata : source.toMeta = host := by
      simp only [source,Create.assignmentState,Create.copied]
      rfl
    have exactState : SvmState.ofMemMeta ir.mem env = source := by
      calc
        SvmState.ofMemMeta ir.mem env = SvmState.ofMemMeta source.mem env :=
          congrArg (fun mem => SvmState.ofMemMeta mem env) image.1
        _ = SvmState.ofMemMeta source.mem source.toMeta :=
          congrArg (SvmState.ofMemMeta source.mem) (image.2.trans metadata.symm)
        _ = source := SvmState.ofMemMeta_toMeta source
    rw [exactState]
    exact MachineCpiInputs.assignment_inputs _ _ _ _ _ _ _ g pin size

end VaultV1.Proofs.MachineAssignInputsReach
