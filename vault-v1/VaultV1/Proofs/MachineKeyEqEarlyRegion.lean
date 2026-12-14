import VaultV1.Proofs.MachineEarlyProgramPointerReach
import VaultV1.Proofs.MachineKeyEqConfigPolicyRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqEarlyRegion
open ArtifactMachine

/-- The first comparison receives the first account owner key and the original
program ID in the serialized trailer, after the actual early parser flow. -/
theorem pair {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[82,61] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 82) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 61) 32 := by
  have pointer := MachineEarlyProgramPointerReach.reached_argument layout reach
    (by simp [MachineEarlyProgramPointerReach.usesProgramPointer])
  have programRegion : MachineHelperBounds.Region x.initStackSp (ir.vregs 61) 32 := by
    rw [pointer]
    exact Or.inl (MachineProgramKeyGeometry.serialized_program_bounds layout)
  exact ⟨MachineKeyEqDirectRegion.slot_source (r := 82) (root := 34)
      (imm := 40) (offset := 40) layout headroom reach
      (by simp [MachineScalarSites.required])
      (by simp [MachineKeyEqDirectRegion.slotRequired]) (by decide) (by omega),
    programRegion⟩

end VaultV1.Proofs.MachineKeyEqEarlyRegion
