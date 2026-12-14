import VaultV1.Proofs.MachineCursorLoopCall

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorCallRegions
open ArtifactMachine

def helperLabelCheck (f : Func) : Bool :=
  if f.name == MachineCursorPersistence.cursorName then
    f.labelPrefix == "fn_0_" && f.params == #[0]
  else true

theorem checked_helper_label : program.helpers.toList.all helperLabelCheck = true := by
  decide +kernel

private theorem cursor_label {hf : Func} {name : String}
    (found : findHelper? program.helpers.toList name = some hf)
    (helperName : hf.name = MachineCursorPersistence.cursorName) :
    name = "fn_0_" ∧ hf = MachineCursorHelper.cursorFunction := by
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have check := List.all_eq_true.mp checked_helper_label hf member
  simp only [helperLabelCheck, helperName, beq_self_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at check
  have label : hf.labelPrefix = name := eq_of_beq
    (List.find?_some (p := fun h : Func => h.labelPrefix == name) found)
  have nameEq : name = "fn_0_" := label.symm.trans check.1
  subst name
  rw [check.1] at found
  rw [MachineCursorHelper.actual_helper] at found
  exact ⟨check.1, (Option.some.inj found).symm⟩

def checkedArgs (b : Block) : Bool := b.stmts.toList.all fun s =>
  match s with
  | .call _ "fn_0_" args =>
    if b.id == 4 then args == #[6]
    else if b.id == 19 || b.id == 102 then
      match args.toList with
      | [source] => MachineCursorChainCalls.chainSources.contains source
      | _ => false
    else true
  | _ => true

theorem checked_args : program.entry.blocks.toList.all checkedArgs = true := by
  decide +kernel

private theorem call_argument {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_0_" args :: rest)) ir env) :
    ∃ source : VReg, args = #[source] ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs source) 88 := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry, _, _, _, _⟩ |
      ⟨_, _, helperDepth, _, _, _⟩
    · exact entry
    · omega
  subst f
  rcases MachineCursorCallSites.reached_no_generic layout reach with impossible |
    ⟨b,member,pre,equation,not22,not105⟩
  · exact False.elim (impossible rfl)
  have site : Stmt.call dst "fn_0_" args ∈ b.stmts.toList := by
    rw [equation]
    simp
  have blocks := List.all_eq_true.mp
    (List.all_eq_true.mp MachineCursorPersistence.checked_cursor_blocks b member)
    (Stmt.call dst "fn_0_" args) site
  simp only [MachineCursorPersistence.cursorCall] at blocks
  have ids : b.id ∈ [4,19,22,102,105] := List.contains_iff_mem.mp blocks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ids
  have block : b.id = 4 ∨ b.id = 19 ∨ b.id = 102 := by
    rcases ids with h4 | h19 | h22 | h102 | h105
    · exact Or.inl h4
    · exact Or.inr (Or.inl h19)
    · exact False.elim (not22 h22)
    · exact Or.inr (Or.inr h102)
    · exact False.elim (not105 h105)
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked_args b member)
    (Stmt.call dst "fn_0_" args) site
  rcases block with h4 | h19 | h102
  · have argsEq : args = #[6] := by simpa [checkedArgs,h4] using check
    subst args
    rcases MachineCursorLoopCall.reached layout headroom reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact ⟨6,rfl,result dst rest rfl⟩
  · have chainArg : ∃ source, args = #[source] ∧
        source ∈ MachineCursorChainCalls.chainSources := by
      cases list : args.toList with
      | nil => simp [h19,list] at check
      | cons source tail =>
        cases tail with
        | nil =>
          have chain : source ∈ MachineCursorChainCalls.chainSources := by
            exact List.contains_iff_mem.mp (by simpa [h19,list] using check)
          exact ⟨source, Array.toList_inj.mp (by simpa using list), chain⟩
        | cons h t => simp [h19,list] at check
    obtain ⟨source,argsEq,chain⟩ := chainArg
    subst args
    rcases MachineCursorChainCalls.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · have value := result dst source rest rfl chain
      have inside := MachineCursorChainCalls.reached_source_inside layout reach chain
      exact ⟨source,rfl,by rw [value.2]; exact MachineCursorRegion.slot_region layout headroom inside⟩
  · have chainArg : ∃ source, args = #[source] ∧
        source ∈ MachineCursorChainCalls.chainSources := by
      cases list : args.toList with
      | nil => simp [h102,list] at check
      | cons source tail =>
        cases tail with
        | nil =>
          have chain : source ∈ MachineCursorChainCalls.chainSources := by
            exact List.contains_iff_mem.mp (by simpa [h102,list] using check)
          exact ⟨source, Array.toList_inj.mp (by simpa using list), chain⟩
        | cons h t => simp [h102,list] at check
    obtain ⟨source,argsEq,chain⟩ := chainArg
    subst args
    rcases MachineCursorChainCalls.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · have value := result dst source rest rfl chain
      have inside := MachineCursorChainCalls.reached_source_inside layout reach chain
      exact ⟨source,rfl,by rw [value.2]; exact MachineCursorRegion.slot_region layout headroom inside⟩

/-- All reachable cursor-helper calls supply an authenticated account slot to
the actual initialized helper parameter register. -/
theorem call_regions {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs) :
    MachineCursorPersistence.CallRegions x := by
  intro f fc saved dst name args rest ir env hf reach found helperName
  obtain ⟨nameEq,hfEq⟩ := cursor_label found helperName
  subst name
  subst hf
  obtain ⟨source,argsEq,region⟩ := call_argument layout headroom reach
  subst args
  simpa [initFuncIRState, MachineCursorHelper.cursorFunction,
    bindParallelVals, IRState.setVReg] using region

end VaultV1.Proofs.MachineCursorCallRegions
