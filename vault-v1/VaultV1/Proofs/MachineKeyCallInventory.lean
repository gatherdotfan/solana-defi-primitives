import VaultV1.Proofs.MachineKeyCopySource

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCallInventory
open ArtifactMachine

def copyArgs : List (Array VReg) :=
  [#[602,228], #[603,229], #[604,231], #[606,530], #[565,212]]

theorem checked_copy : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => match s with
      | .call _ "fn_4_" args => copyArgs.contains args
      | _ => true)) = true := by decide +kernel

theorem checked_helper : program.helpers.toList.all (fun f =>
    if f.name == "LeanSVM.pubkeyCopy" then
      f.labelPrefix == "fn_4_" && f.params == #[0,1]
    else true) = true := by decide +kernel

theorem checked_equal_helper : program.helpers.toList.all (fun f =>
    if f.name == "LeanSVM.pubkeyEq" then
      f.labelPrefix == "fn_1_" && f.params == #[0,1]
    else true) = true := by decide +kernel

def equalArgs : List (Array VReg) :=
  [#[82,61], #[99,100], #[103,100], #[105,106], #[108,106], #[111,106],
   #[228,229], #[228,231], #[229,231], #[285,212], #[293,228],
   #[300,229], #[307,231], #[328,309], #[347,309], #[461,228],
   #[463,229], #[465,231], #[520,505], #[530,505], #[543,535],
   #[595,212]]

noncomputable def equalCallCount : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter (fun s => match s with
    | .call _ "fn_1_" _ => true
    | _ => false)).length) 0

theorem equal_call_count : equalCallCount = 25 := by decide +kernel

theorem checked_equal : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => match s with
      | .call _ "fn_1_" args => equalArgs.contains args
      | _ => true)) = true := by decide +kernel

theorem reached_copy_args {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env) :
    args = #[602,228] ∨ args = #[603,229] ∨ args = #[604,231] ∨
      args = #[606,530] ∨ args = #[565,212] := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry, _, _, _, _⟩ |
      ⟨_, _, helperDepth, _, _, _⟩
    · exact entry
    · omega
  subst f
  obtain ⟨b,member,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have site : Stmt.call dst "fn_4_" args ∈ b.stmts.toList := by
    rw [equation]
    simp
  have selected := List.all_eq_true.mp (List.all_eq_true.mp checked_copy b member)
    (.call dst "fn_4_" args) site
  have allowed : args ∈ copyArgs := by
    exact List.contains_iff_mem.mp (by simpa using selected)
  simpa [copyArgs] using allowed

/-- Every reached account-key copy site supplies both complete 32-byte
regions. The fifth call, which copies the program ID into the workspace,
is separated as its own remaining provenance obligation. -/
theorem reached_account_copy_regions {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env)
    (accountCopy : args ≠ #[565,212]) :
    ∃ r0 r1 : VReg, args = #[r0,r1] ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r0) 32 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs r1) 32 := by
  rcases reached_copy_args reach with a | b | c | d | workspace
  · subst args
    exact ⟨602,228,rfl,
      MachineKeyCopyDestination.first_key layout headroom reach,
      MachineKeyCopySource.first_key layout headroom reach⟩
  · subst args
    exact ⟨603,229,rfl,
      MachineKeyCopyDestination.second_key layout headroom reach,
      MachineKeyCopySource.second_key layout headroom reach⟩
  · subst args
    exact ⟨604,231,rfl,
      MachineKeyCopyDestination.third_key layout headroom reach,
      MachineKeyCopySource.third_key layout headroom reach⟩
  · subst args
    exact ⟨606,530,rfl,
      MachineKeyCopyDestination.fourth_key layout headroom reach,
      MachineKeyCopySource.fourth_key layout headroom reach⟩
  · exact False.elim (accountCopy workspace)

theorem reached_account_copy_parameters {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt} {hf : Func}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env)
    (found : findHelper? program.helpers.toList "fn_4_" = some hf)
    (copy : hf.name = "LeanSVM.pubkeyCopy")
    (accountCopy : args ≠ #[565,212]) :
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 32 ∧
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 1) 32 := by
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have checked := List.all_eq_true.mp checked_helper hf member
  have params : hf.params = #[0,1] := by
    simp only [copy, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.2
  obtain ⟨r0,r1,argsEq,region0,region1⟩ :=
    reached_account_copy_regions layout headroom reach accountCopy
  subst args
  simpa [initFuncIRState, params, bindParallelVals, IRState.setVReg]
    using And.intro region0 region1

end VaultV1.Proofs.MachineKeyCallInventory
