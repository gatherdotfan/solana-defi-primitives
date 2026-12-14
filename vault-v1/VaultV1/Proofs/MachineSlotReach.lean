import VaultV1.Proofs.MachineSlotCertificate
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSlotReach
open ArtifactMachine MachineSlotSeeds MachineSlotCertificate

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block bid => ∀ r ∈ facts bid, Known x specs ir r
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ ∀ r ∈ facts b.id, Known x specs ir r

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

private theorem step {x specs d s rest ir post}
    (held : Holds x specs d (.stmts (s :: rest)) ir)
    (effect : ∀ r, s.defReg? ≠ some r → post.vregs r = ir.vregs r) :
    Holds x specs d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · intro r fact
      have statement : s ∈ b.stmts.toList := by rw [equation]; simp
      have same := effect r (no_definitions b member r fact s statement)
      exact ⟨same.trans (state r fact).1, (state r fact).2⟩

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (r : VReg) (different : dst ≠ some r) :
    (retState ir dst value mem).vregs r = ir.vregs r := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : r ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d r _ ne, IRState.setMem_vregs]

private theorem block_output {x : LowerObservation.Input} {specs ixLen fc saved bid ir env b fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x program.entry fc 0 saved (.block bid) ir env)
    (held : ∀ r ∈ facts bid, Known x specs ir r)
    (found : findBlock? program.entry.blocks.toList bid = some b)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel b.stmts.toList ir env = some (post, final)) :
    ∀ r ∈ output b.id, Known x specs post r := by
  by_cases three : bid = 19
  · subst bid
    rw [actual_three] at found
    cases found
    exact MachineSlotSeeds.three layout reach run
  · by_cases eight : bid = 102
    · subst bid
      rw [actual_eight] at found
      cases found
      exact MachineSlotSeeds.eight layout reach run
    · intro r member
      have fact : r ∈ facts b.id := by
        simpa only [output, found_id found, three, eight, ↓reduceIte] using member
      have factOriginal : r ∈ facts bid := by simpa only [found_id found] using fact
      have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel
        b.stmts.toList ir post env final r (no_definitions b (List.mem_of_find?_eq_some found) r fact) run
      exact ⟨same.trans (held r factOriginal).1, (held r factOriginal).2⟩

/-- The actual guarded parser seeds flow through every reachable later block
and statement. Unknown helper/syscall results may not replace these registers;
that noninterference is checked against the real optimized program. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x specs depth loc ir := by
  induction reach with
  | entry =>
    apply Or.inr
    intro r member
    rw [checked.1] at member
    cases member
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
      · have afterBlock := block_output layout previous held found run
        apply Or.inr
        intro r fact
        have predecessor := edge b (List.mem_of_find?_eq_some found) tgt (jump_successor jump) r fact
        have factTarget : r ∈ facts tb.id := by simpa only [found_id target] using fact
        have same := MachineRegisterFacts.parameters_preserve post tb.params args r
          (parameters tb (List.mem_of_find?_eq_some target) r
            (selected tb (List.mem_of_find?_eq_some target) r factTarget))
        exact ⟨same.trans (afterBlock r predecessor).1, (afterBlock r predecessor).2⟩
    · exact Or.inl zero

end VaultV1.Proofs.MachineSlotReach
