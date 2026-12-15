import VaultV1.Proofs.MachineCpiNativeInputsReach
import VaultV1.Proofs.MachineCpiDescriptorNative
import VaultV1.Proofs.MachineNativeMeta

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiDescriptorReach
open ArtifactMachine MachineFrameGeometry
set_option maxRecDepth 4096

/-- The actual Allocate host preserves the complete six-word seed table.
Its source image, System pin and memory geometry are derived from reachability;
only the native runtime configuration is supplied as a host boundary. -/
theorem allocate_preserves {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall (some 576) "sol_invoke_signed_c" args :: rest)) ir env)
    (native : MachineNativeMeta.Native env)
    (rv : UInt64) (post : UInt64 → UInt8) (final : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs ir args) ir.mem env =
      some (rv,post,final)) :
    ∀ a, LeanSVM.Compiler.LowerSyscallFraming.Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨start,host,_,_,origin,executed⟩ |
      ⟨_,_,impossible,_⟩
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inl rfl) origin
    have pin := MachineCpiSystemGuard.at_block (Or.inl rfl) origin
    have image := MachineCpiMarshallingReach.allocate_from_reached_block origin 0 ir env executed
    let source := Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)
    have metadata : source.toMeta = host := by rfl
    have hostEq : env = source.toMeta := image.2.trans metadata.symm
    have sourceNative : source.cpiHandler = defaultCpiHandler := by
      change host.cpiHandler = defaultCpiHandler
      rw [← image.2]
      exact native.handler
    have sourceBaseline : source.cpiBaselineMem = none := by
      change host.cpiBaselineMem = none
      rw [← image.2]
      exact native.baseline
    have sourceLinked : source.linkedCalleeProgs = [] := by
      change host.linkedCalleeProgs = []
      rw [← image.2]
      exact native.linked
    have address : x.initStackSp - 448 + 280 = x.initStackSp - 168 := by
      simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
      rfl
    have arguments := MachinePdaCpiArgs.reached_cpi_source_args reach
    rw [address] at arguments
    have call : solanaSyscallSem.call "sol_invoke_signed_c"
        (MachineCpiSite.args (x.initStackSp - 168)) source.mem source.toMeta = some (rv,post,final) := by
      rw [arguments, image.1, hostEq] at run
      exact run
    have frame := MachineCpiDescriptorNative.allocation_call_preserves
      x.initStackSp (x.initStackSp - 168) (accPtr x.ptr [] 0) (start.vregs 176)
      (start.vregs 534) (SvmState.ofMemMeta start.mem host) source g pin rfl
      sourceNative sourceBaseline sourceLinked
      rv post final call
    intro a inside
    exact (frame a inside).trans (congrFun image.1.symm a)
  · cases impossible

end VaultV1.Proofs.MachineCpiDescriptorReach
