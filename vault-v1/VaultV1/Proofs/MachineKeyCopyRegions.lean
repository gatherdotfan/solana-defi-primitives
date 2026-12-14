import VaultV1.Proofs.MachineKeyCopyWorkspace

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCopyRegions
open ArtifactMachine

/-- Every reached copy call, including the program-ID copy into the actual
caller workspace, supplies two complete authenticated 32-byte regions. -/
theorem reached_arguments {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env) :
    ∃ r0 r1 : VReg, args = #[r0,r1] ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r0) 32 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r1) 32 := by
  by_cases workspace : args = #[565,212]
  · subst args
    exact ⟨565,212,rfl,MachineKeyCopyWorkspace.region reach,
      MachineKeyProgramRegion.reached_argument layout reach (by decide +kernel)⟩
  · exact MachineKeyCallInventory.reached_account_copy_regions
      layout headroom reach workspace

theorem reached_parameters {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt} {hf : Func}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env)
    (found : findHelper? program.helpers.toList "fn_4_" = some hf)
    (copy : hf.name = "LeanSVM.pubkeyCopy") :
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 32 ∧
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 1) 32 := by
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have checked := List.all_eq_true.mp MachineKeyCallInventory.checked_helper hf member
  have params : hf.params = #[0,1] := by
    simp only [copy, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.2
  obtain ⟨r0,r1,argsEq,region0,region1⟩ :=
    reached_arguments layout headroom reach
  subst args
  simpa [initFuncIRState, params, bindParallelVals, IRState.setVReg]
    using And.intro region0 region1

end VaultV1.Proofs.MachineKeyCopyRegions
