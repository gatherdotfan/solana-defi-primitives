import VaultV1.Proofs.MachineKeyHelperPersistence
import VaultV1.Proofs.MachineProgramKeyGeometry

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyProgramRegion
open ArtifactMachine

/-- Every reached helper call that passes register 212 receives the original
32-byte serialized program ID in account memory. This covers the program-key
side of the key-copy and key-comparison calls that use this register. -/
theorem reached_argument {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {name : String} {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: rest)) ir env)
    (used : args.contains 212 = true) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 212) 32 := by
  have pointer := MachineProgramPointerReach.reached_argument layout reach
    (by simpa [MachineProgramPointerReach.usesProgramPointer] using used)
  rw [pointer]
  exact Or.inl (MachineProgramKeyGeometry.serialized_program_bounds layout)

end VaultV1.Proofs.MachineKeyProgramRegion
