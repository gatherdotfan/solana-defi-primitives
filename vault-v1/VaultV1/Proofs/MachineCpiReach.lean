import VaultV1.Proofs.MachinePdaCpiArgs
import VaultV1.Proofs.MachineCpiSite
import VaultV1.Proofs.MachineCpiHost

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement ProgramCallRefinement
open CompileProofs LowerProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiReach
open ArtifactMachine MachineFrameGeometry

/-- Reached CPI framing at the exact optimized argument tuple. The remaining
premise identifies the reached IR memory and metadata with the source site. -/
theorem reached_cpi_frame {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {depth : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (s : SvmState) (siteMem : ir.mem = s.mem) (siteMeta : env = s.toMeta)
    (footprint : MachineCpiSite.Footprint x.initStackSp s (x.initStackSp - 448 + 280))
    (host : MachineCpiHost.NativeHost s)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  have argsEq := MachinePdaCpiArgs.reached_cpi_source_args reach
  rw [siteMem] at agree
  rw [argsEq, siteMem, siteMeta]
  exact MachineCpiSite.spill_frame x.initStackSp (x.initStackSp - 448 + 280)
    s machMem footprint host.native host.baseline host.linked host.returns
    agree rv post env'

end VaultV1.Proofs.MachineCpiReach
