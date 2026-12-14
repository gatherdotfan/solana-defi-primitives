import VaultV1.Proofs.MachineKeyEqEarlyRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqAllRegions
open ArtifactMachine

theorem reached_args {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env) :
    args ∈ MachineKeyCallInventory.equalArgs := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry, _, _, _, _⟩ |
      ⟨_, _, helperDepth, _, _, _⟩
    · exact entry
    · omega
  subst f
  obtain ⟨b,member,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have site : Stmt.call dst "fn_1_" args ∈ b.stmts.toList := by
    rw [equation]
    simp
  have selected := List.all_eq_true.mp
    (List.all_eq_true.mp MachineKeyCallInventory.checked_equal b member)
    (.call dst "fn_1_" args) site
  exact List.contains_iff_mem.mp (by simpa using selected)

/-- Every reached pubkey equality helper invocation has two complete
32-byte argument regions, including all 25 sites in the optimized entry. -/
theorem reached_regions {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env) :
    ∃ r0 r1 : VReg, args = #[r0,r1] ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r0) 32 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r1) 32 := by
  have allowed := reached_args reach
  simp only [MachineKeyCallInventory.equalArgs, List.mem_cons,
    List.not_mem_nil, or_false] at allowed
  rcases allowed with h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h
  · subst args; exact ⟨82,61,rfl,MachineKeyEqEarlyRegion.pair layout headroom reach⟩
  · subst args; exact ⟨99,100,rfl,MachineKeyEqDirectRegion.two_account_keys layout headroom reach⟩
  · subst args; exact ⟨103,100,rfl,MachineKeyEqDirectRegion.stored_owner_and_account layout headroom reach⟩
  · subst args; exact ⟨105,106,rfl,MachineKeyEqDirectRegion.first_stored_key layout headroom reach⟩
  · subst args; exact ⟨108,106,rfl,MachineKeyEqDirectRegion.second_stored_key layout headroom reach⟩
  · subst args; exact ⟨111,106,rfl,MachineKeyEqDirectRegion.third_stored_key layout headroom reach⟩
  · subst args; exact ⟨228,229,rfl,MachineKeyEqCoreRegions.first_second layout headroom reach⟩
  · subst args; exact ⟨228,231,rfl,MachineKeyEqCoreRegions.first_third layout headroom reach⟩
  · subst args; exact ⟨229,231,rfl,MachineKeyEqCoreRegions.second_third layout headroom reach⟩
  · subst args; exact ⟨285,212,rfl,MachineKeyEqSysvarRegion.pair layout headroom reach⟩
  · subst args; exact ⟨293,228,rfl,MachineKeyEqConfigMemberRegion.first_member layout headroom reach⟩
  · subst args; exact ⟨300,229,rfl,MachineKeyEqConfigMemberRegion.second_member layout headroom reach⟩
  · subst args; exact ⟨307,231,rfl,MachineKeyEqConfigMemberRegion.third_member layout headroom reach⟩
  · subst args; exact ⟨328,309,rfl,MachineKeyEq309Region.account_pair layout headroom reach⟩
  · subst args; exact ⟨347,309,rfl,MachineKeyEq309Region.vault_pair layout headroom reach⟩
  · subst args; exact ⟨461,228,rfl,MachineKeyEqConfigPolicyRegion.first_member layout headroom reach⟩
  · subst args; exact ⟨463,229,rfl,MachineKeyEqConfigPolicyRegion.second_member layout headroom reach⟩
  · subst args; exact ⟨465,231,rfl,MachineKeyEqConfigPolicyRegion.third_member layout headroom reach⟩
  · subst args; exact ⟨520,505,rfl,MachineKeyEqStackRegions.second_account_workspace layout headroom reach⟩
  · subst args; exact ⟨530,505,rfl,MachineKeyEqStackRegions.first_account_workspace layout headroom reach⟩
  · subst args; exact ⟨543,535,rfl,MachineKeyEqStackRegions.vault_workspace layout headroom reach⟩
  · subst args; exact ⟨595,212,rfl,MachineKeyEqDirectRegion.program_key layout headroom reach⟩

theorem reached_parameters {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt} {hf : Func}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (found : findHelper? program.helpers.toList "fn_1_" = some hf)
    (equal : hf.name = "LeanSVM.pubkeyEq") :
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 32 ∧
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 1) 32 := by
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have checked := List.all_eq_true.mp MachineKeyCallInventory.checked_equal_helper hf member
  have params : hf.params = #[0,1] := by
    simp only [equal, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.2
  obtain ⟨r0,r1,argsEq,region0,region1⟩ :=
    reached_regions layout headroom reach
  subst args
  simpa [initFuncIRState, params, bindParallelVals, IRState.setVReg]
    using And.intro region0 region1

end VaultV1.Proofs.MachineKeyEqAllRegions
