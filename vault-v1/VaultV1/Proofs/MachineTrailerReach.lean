import VaultV1.Proofs.MachineNoParserLoops
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineTrailerReach
open ArtifactMachine MachineSlotSeeds MachineSlotCertificate

def pointerReg (marker : VReg) : VReg := if marker = 34 then 38 else 180

def Known (x : LowerObservation.Input) (specs : List SerializedAccSpec) (bid : BlockId) (ir : IRState) : Prop :=
  ∀ marker ∈ [34,171], marker ∈ facts bid → ir.vregs (pointerReg marker) = afterAccsPtr x.ptr specs

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block bid => Known x specs bid ir
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ Known x specs b.id ir

theorem checked_defs : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => s.defReg? != some 38 && s.defReg? != some 180)) = true := by decide +kernel

theorem checked_params : program.entry.blocks.toList.all (fun b =>
    b.id == 20 || b.id == 103 || (!b.params.contains 38 && !b.params.contains 180)) = true := by decide +kernel

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem jump_successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

private theorem no_definition (b : Block) (member : b ∈ program.entry.blocks.toList)
    (s : Stmt) (statement : s ∈ b.stmts.toList) (marker : VReg) (marked : marker ∈ [34,171]) :
    s.defReg? ≠ some (pointerReg marker) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked_defs b member) s statement
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at marked
  rcases marked with rfl | rfl
  · simpa [pointerReg] using a
  · simpa [pointerReg] using b

private theorem transfer {x : LowerObservation.Input} {specs ixLen fc saved bid ir env b fuel post final tgt args tb}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x program.entry fc 0 saved (.block bid) ir env)
    (held : Known x specs bid ir)
    (found : findBlock? program.entry.blocks.toList bid = some b)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel b.stmts.toList ir env = some (post, final))
    (jump : evalIRTerm b.term post = .jump tgt args)
    (target : findBlock? program.entry.blocks.toList tgt = some tb) :
    Known x specs tgt (bindBlockParams tb.params args post) := by
  have noLoops := MachineNoParserLoops.reached layout reach
  rcases noLoops with impossible | loops
  · exact False.elim (impossible rfl)
  · by_cases three : bid = 19
    · subst bid
      rw [MachineSlotSeeds.actual_three] at found
      cases found
      have seed := MachineTrailerSeeds.three layout reach run
      simp only [blockThree, evalIRTerm] at jump
      cases jump
      rw [MachineNoParserLoops.actual_three] at target
      cases target
      intro marker marked fact
      have options : marker = 34 ∨ marker = 171 := by simpa using marked
      rcases options with rfl | rfl
      · simpa [pointerReg, bindBlockParams, bindParallelVals, MachineNoParserLoops.loopThree, IRState.setVReg] using seed.2.1
      · have : (171 : VReg) ∉ facts 20 := by decide +kernel
        exact False.elim (this fact)
    · by_cases eight : bid = 102
      · subst bid
        rw [MachineSlotSeeds.actual_eight] at found
        cases found
        have seed := MachineTrailerSeeds.eight layout reach run
        simp only [blockEight, evalIRTerm] at jump
        cases jump
        rw [MachineNoParserLoops.actual_eight] at target
        cases target
        intro marker marked fact
        have options : marker = 34 ∨ marker = 171 := by simpa using marked
        rcases options with rfl | rfl
        · have : (34 : VReg) ∉ facts 103 := by decide +kernel
          exact False.elim (this fact)
        · simpa [pointerReg, bindBlockParams, bindParallelVals, MachineNoParserLoops.loopEight, IRState.setVReg] using seed.2.1
      · have not22 : bid ≠ 22 := loops.2.1
        have not105 : bid ≠ 105 := loops.2.2.2
        have incoming := List.all_eq_true.mp (List.all_eq_true.mp MachineNoParserLoops.checked b
          (List.mem_of_find?_eq_some found)) tgt (jump_successor jump)
        have target20 : tgt ≠ 20 := by
          intro eq
          have source : bid = 19 ∨ bid = 22 := by simpa [MachineNoParserLoops.checkedEdge, eq, found_id found] using incoming
          rcases source with bad | bad
          · exact three bad
          · exact not22 bad
        have target103 : tgt ≠ 103 := by
          intro eq
          have source : bid = 102 ∨ bid = 105 := by simpa [MachineNoParserLoops.checkedEdge, eq, found_id found] using incoming
          rcases source with bad | bad
          · exact eight bad
          · exact not105 bad
        intro marker marked fact
        have outgoing := edge b (List.mem_of_find?_eq_some found) tgt (jump_successor jump) marker fact
        have oldFact : marker ∈ facts bid := by simpa only [output, found_id found, three, eight, ↓reduceIte] using outgoing
        have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel b.stmts.toList ir post env final
          (pointerReg marker) (fun s hs => no_definition b (List.mem_of_find?_eq_some found) s hs marker marked) run
        have params := List.all_eq_true.mp checked_params tb (List.mem_of_find?_eq_some target)
        have guards : (tb.id == 20) = false ∧ (tb.id == 103) = false := by simp [found_id target, target20, target103]
        simp only [guards.1, guards.2, Bool.false_or, Bool.and_eq_true] at params
        have absent : pointerReg marker ∉ tb.params.toList := by
          have options : marker = 34 ∨ marker = 171 := by simpa using marked
          rcases options with rfl | rfl
          all_goals simp only [pointerReg, show (171 : VReg) ≠ 34 by decide, ↓reduceIte]
          all_goals intro member
          all_goals have yes := List.contains_iff_mem.mpr member
          all_goals simp only [Array.contains_toList] at yes
          · rw [yes] at params; cases params.1
          · rw [yes] at params; cases params.2
        exact (MachineRegisterFacts.parameters_preserve post tb.params args (pointerReg marker) absent).trans
          (same.trans (held marker marked oldFact))

private theorem step {x specs d s rest ir post}
    (held : Holds x specs d (.stmts (s :: rest)) ir)
    (effect : ∀ r, s.defReg? ≠ some r → post.vregs r = ir.vregs r) :
    Holds x specs d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · intro marker marked fact
      have statement : s ∈ b.stmts.toList := by rw [equation]; simp
      exact (effect _ (no_definition b member s statement marker marked)).trans (state marker marked fact)

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (r : VReg) (different : dst ≠ some r) :
    (retState ir dst value mem).vregs r = ir.vregs r := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : r ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d r _ ne, IRState.setMem_vregs]

/-- Both later parser trailer registers have their original serialized value
at every reached block and statement where the checked table uses them. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) : Holds x specs depth loc ir := by
  induction reach with
  | entry =>
    apply Or.inr
    intro marker marked fact
    rw [MachineSlotCertificate.checked.1] at fact
    cases fact
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero zero)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        simpa only [found_id found] using held
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun r absent => evalIRStmt_vreg_of_defReg_ne _ _ _ _ absent run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun r absent => returned ir dst rv mem' r absent)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun r absent => returned ir dst rv mem' r absent)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero rfl)
      · exact Or.inr (transfer layout previous held found run jump target)
    · exact Or.inl zero

end VaultV1.Proofs.MachineTrailerReach
