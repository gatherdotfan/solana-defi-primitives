import VaultV1.Proofs.MachineEarlyProgramPointerCertificate
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineEarlyProgramPointerReach
open ArtifactMachine MachineEarlyProgramPointerSeeds MachineEarlyProgramPointerCertificate

def Known (x : LowerObservation.Input) (specs : List SerializedAccSpec) (ixLen : UInt64) (ir : IRState) (r : VReg) : Prop :=
  ir.vregs r = if r = 48 then ixLen else afterAccsPtr x.ptr specs + 8 + ixLen

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block bid => ∀ r ∈ facts bid, Known x specs ixLen ir r
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ ∀ r ∈ facts b.id, Known x specs ixLen ir r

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

private theorem step {x specs ixLen d s rest ir post}
    (held : Holds x specs ixLen d (.stmts (s :: rest)) ir)
    (effect : ∀ r, s.defReg? ≠ some r → post.vregs r = ir.vregs r) :
    Holds x specs ixLen d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · intro r fact
      have statement : s ∈ b.stmts.toList := by rw [equation]; simp
      have same := effect r (no_definitions b member r fact s statement)
      exact same.trans (state r fact)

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
    (held : ∀ r ∈ facts bid, Known x specs ixLen ir r)
    (found : findBlock? program.entry.blocks.toList bid = some b)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel b.stmts.toList ir env = some (post, final)) :
    ∀ r ∈ output b.id, Known x specs ixLen post r := by
  by_cases lengthSite : bid = 24
  · subst bid
    rw [actual_length] at found
    cases found
    intro r member
    have eq : r = 48 := by simpa [output, lengthBlock] using member
    subst r
    exact length_value layout reach run
  · by_cases pointerSite : bid = 33
    · subst bid
      rw [actual_pointer] at found
      cases found
      intro r member
      have options : r = 48 ∨ r = 61 := by simpa [output, pointerBlock] using member
      rcases options with rfl | rfl
      · have member48 : (48 : VReg) ∈ facts 33 := by decide +kernel
        have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel
          pointerBlock.stmts.toList ir post env final 48
          (no_definitions pointerBlock (List.mem_of_find?_eq_some actual_pointer) 48 member48) run
        exact same.trans (held 48 member48)
      · have currentLength : ir.vregs 48 = ixLen := held 48 (by decide +kernel)
        exact pointer_value layout reach currentLength run
    · intro r member
      have fact : r ∈ facts b.id := by
        simpa only [output, found_id found, lengthSite, pointerSite, ↓reduceIte] using member
      have factOriginal : r ∈ facts bid := by simpa only [found_id found] using fact
      have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel
        b.stmts.toList ir post env final r (no_definitions b (List.mem_of_find?_eq_some found) r fact) run
      exact same.trans (held r factOriginal)

/-- The actual instruction-length and program-pointer values flow through every reachable later block
and statement. Unknown helper/syscall results may not replace these registers;
that noninterference is checked against the real optimized program. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x specs ixLen depth loc ir := by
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
        exact same.trans (afterBlock r predecessor)
    · exact Or.inl zero

def usesProgramPointer : Stmt → Bool
  | .call _ _ args | .syscall _ _ args => args.contains 61
  | _ => false

theorem checked_uses : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => !usesProgramPointer s || (facts b.id).contains 61)) = true := by
  decide +kernel

/-- Every actual helper/syscall argument referencing register 61 receives the
original program-id pointer, computed from the actual serialized trailer and
instruction length, rather than a static register-name assumption. -/
theorem reached_argument {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (used : usesProgramPointer s = true) :
    ir.vregs 61 = afterAccsPtr x.ptr specs + 8 + ixLen := by
  rcases reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked_uses b member) s memberStmt
    have included : (facts b.id).contains 61 = true := by simpa [used] using check
    have value := known 61 (List.contains_iff_mem.mp included)
    simpa [Known] using value

end VaultV1.Proofs.MachineEarlyProgramPointerReach
