import VaultV1.Proofs.MachineCursorCall
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorInvariant
open ArtifactMachine

def blockZero : Block :=
  {id := 0, stmts := #[.stackAddr 2 (-448), .load .b8 3 0 0, .binImm .add64 5 0 8], term := .jmp 2 #[5,3]}
def blockLoop : Block :=
  {id := 2, params := #[6,7], term := .brCmpImm .ne 7 0 4 #[] 6 #[]}
def blockStep : Block :=
  {id := 4, stmts := (MachineCursorCall.loopBody 6 7 12 14).toArray, term := .jmp 2 #[12,14]}

theorem actual_zero : findBlock? program.entry.blocks.toList 0 = some blockZero := rfl
theorem actual_loop : findBlock? program.entry.blocks.toList 2 = some blockLoop := rfl
theorem actual_step : findBlock? program.entry.blocks.toList 4 = some blockStep := rfl

def Loop (x : LowerObservation.Input) (specs : List SerializedAccSpec) (ir : IRState)
    (strict : Bool) : Prop := ir.mem = x.initMem ∧ ∃ i,
  i ≤ specs.length ∧ (strict = true → i < specs.length) ∧
  ir.vregs 6 = accPtr x.ptr specs i ∧ ir.vregs 7 = UInt64.ofNat (specs.length - i)

def BlockInvariant (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (bid : BlockId) (ir : IRState) : Prop :=
  if bid = 0 then ir.mem = x.initMem ∧ ir.vregs 0 = x.ptr
  else if bid = 2 then Loop x specs ir false
  else if bid = 4 then Loop x specs ir true
  else ir.vregs 6 = afterAccsPtr x.ptr specs

private theorem keep_register (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta) (r : VReg)
    (absent : ∀ s ∈ ss, s.defReg? ≠ some r)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.vregs r = ir.vregs r := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have hs : s.defReg? ≠ some r := absent s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, t.defReg? ≠ some r := fun t ht => absent t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s <;> dsimp only at run hs
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact (ih _ _ tail run).trans (by rfl)
      | exact (ih _ _ tail run).trans (by
          simp only [Stmt.defReg?, ne_eq, Option.some.injEq] at hs
          simp [IRState.setVReg, Ne.symm hs])
      | exact (ih _ _ tail run).trans (LowerProofs.evalIRStmt_vreg_of_defReg_ne _ _ _ _ hs ‹_›)

def ordinary (b : Block) : Bool :=
  if b.id == 0 || b.id == 2 || b.id == 4 then true else
    b.stmts.toList.all (fun s => s.defReg? != some 6) &&
    b.term.succs.toList.all (fun t => t != 0 && t != 2 && t != 4)

theorem checked_ordinary : program.entry.blocks.toList.all ordinary = true := by decide +kernel

theorem checked_parameters : program.entry.blocks.toList.all
    (fun b => if b.id == 2 then true else !b.params.contains 6) = true := by decide +kernel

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

private theorem nonzero_count (len i : Nat) (bound : len < 2 ^ 64) (inside : i ≤ len) :
    UInt64.ofNat (len - i) = 0 ↔ i = len := by
  constructor
  · intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natEq
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [z] at natEq
    omega
  · intro eq; subst i; simp

/-- The guarded optimized loop has a genuine decreasing serialized-account
index. This invariant is about actual block execution, not assumed registers. -/
theorem transfer {x : LowerObservation.Input} {specs ixLen bid ir env b fuel post final tgt args tb}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (held : BlockInvariant x specs bid ir)
    (found : findBlock? program.entry.blocks.toList bid = some b)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel b.stmts.toList ir env = some (post, final))
    (jump : evalIRTerm b.term post = .jump tgt args)
    (target : findBlock? program.entry.blocks.toList tgt = some tb) :
    BlockInvariant x specs tgt (bindBlockParams tb.params args post) := by
  by_cases zero : bid = 0
  · subst bid
    rw [actual_zero] at found
    cases found
    obtain ⟨memory, ptr⟩ := held
    simp only [blockZero, evalIRProgStmts_cons_eq, evalIRStmt,
      evalIRProgStmts_nil] at run
    cases run
    simp only [blockZero, evalIRTerm] at jump
    cases jump
    rw [actual_loop] at target
    cases target
    simp only [BlockInvariant, show (2 : BlockId) ≠ 0 by decide, ↓reduceIte]
    refine ⟨memory, 0, Nat.zero_le _, by simp, ?_, ?_⟩
    · simp [bindBlockParams, bindParallelVals, blockLoop, IRState.setVReg, ptr, SourceLayout.first_account]
      rfl
    · have length := layout.numAccsEq
      rw [svmState_readU64_eq_loadBytes] at length
      change Proofs.loadBytes ir.mem (ir.vregs 0 + Proofs.signExt16 0) .b8 = UInt64.ofNat (specs.length - 0)
      simpa only [show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero, ptr, memory, Nat.sub_zero] using length
  · by_cases loop : bid = 2
    · subst bid
      rw [actual_loop] at found
      cases found
      rw [show blockLoop.stmts.toList = [] by rfl, evalIRProgStmts_nil] at run
      cases run
      have held' : Loop x specs ir false := by simpa [BlockInvariant] using held
      obtain ⟨memory, i, inside, _, ptr, count⟩ := held'
      simp only [blockLoop, evalIRTerm, CmpOp.evalU64, show Proofs.signExt32 0 = 0 by rfl] at jump
      by_cases endCount : ir.vregs 7 = 0
      · simp [endCount] at jump
        rcases jump with ⟨rfl, rfl⟩
        have endIndex := (nonzero_count specs.length i layout.lenLt64 inside).mp (count.symm.trans endCount)
        have targetId := found_id target
        have paramCheck := List.all_eq_true.mp checked_parameters tb (List.mem_of_find?_eq_some target)
        simp only [targetId, show ((6 : BlockId) == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.not_eq_true'] at paramCheck
        have noParam : 6 ∉ tb.params.toList := by
          intro member
          have yes := List.contains_iff_mem.mpr member
          simp only [Array.contains_toList] at yes
          rw [yes] at paramCheck
          cases paramCheck
        have preserve := MachineRegisterFacts.parameters_preserve ir tb.params #[] 6 noParam
        simp only [BlockInvariant, show (6 : BlockId) ≠ 0 by decide, show (6 : BlockId) ≠ 2 by decide,
          show (6 : BlockId) ≠ 4 by decide, ↓reduceIte]
        rw [preserve, ptr, endIndex]
        rfl
      · simp [endCount] at jump
        rcases jump with ⟨rfl, rfl⟩
        rw [actual_step] at target
        cases target
        have strict : i < specs.length := by
          have ne : i ≠ specs.length := by
            intro eq
            exact endCount (count.trans ((nonzero_count specs.length i layout.lenLt64 inside).mpr eq))
          omega
        change Loop x specs (bindBlockParams blockStep.params #[] ir) true
        simpa [bindBlockParams, bindParallelVals, blockStep] using
          (show Loop x specs ir true from ⟨memory, i, inside, fun _ => strict, ptr, count⟩)
    · by_cases step : bid = 4
      · subst bid
        rw [actual_step] at found
        cases found
        have held' : Loop x specs ir true := by simpa [BlockInvariant] using held
        obtain ⟨memory, i, inside, strict, ptr, count⟩ := held'
        have currentLayout : ValidSerializedInput ({mem := ir.mem} : SvmState) x.ptr specs ixLen := by
          rw [memory]; exact layout
        have body := MachineCursorCall.body fuel ir post env final 6 7 12 14 (by decide)
          x.ptr specs ixLen i currentLayout (strict rfl) ptr count run
        obtain ⟨rfl, rfl⟩ := body
        simp only [blockStep, evalIRTerm] at jump
        cases jump
        rw [actual_loop] at target
        cases target
        change Loop x specs _ false
        refine ⟨memory, i + 1, by have := strict rfl; omega, by simp, ?_, ?_⟩
        all_goals simp [bindBlockParams, bindParallelVals, blockLoop, IRState.setVReg]
      · have member := List.mem_of_find?_eq_some found
        have checked := List.all_eq_true.mp checked_ordinary b member
        have guard : (bid == 0 || bid == 2 || bid == 4) = false := by simp [zero, loop, step]
        simp only [ordinary, found_id found, guard, Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨statements, edges⟩ := Bool.and_eq_true_iff.mp checked
        have old : ir.vregs 6 = afterAccsPtr x.ptr specs := by
          simpa [BlockInvariant, zero, loop, step] using held
        have same := keep_register program solanaSyscallSem fuel b.stmts.toList ir post env final 6
          (by intro s hs; simpa using List.all_eq_true.mp statements s hs) run
        have targetCheck := List.all_eq_true.mp edges tgt (jump_successor jump)
        have targetNe : tgt ≠ 0 ∧ tgt ≠ 2 ∧ tgt ≠ 4 := by simpa only [Bool.and_eq_true, bne_iff_ne, and_assoc] using targetCheck
        have params := List.all_eq_true.mp checked_parameters tb (List.mem_of_find?_eq_some target)
        simp only [found_id target, beq_iff_eq, targetNe.2.1, ↓reduceIte,
          Bool.not_eq_true'] at params
        have noParam : 6 ∉ tb.params.toList := by
          intro member
          have yes := List.contains_iff_mem.mpr member
          simp only [Array.contains_toList] at yes
          rw [yes] at params
          cases params
        simp only [BlockInvariant, targetNe.1, targetNe.2.1, targetNe.2.2, ↓reduceIte]
        exact (MachineRegisterFacts.parameters_preserve post tb.params args 6 noParam).trans (same.trans old)

/-- The serialized traversal invariant is established over actual optimized IR
reachability, including loops and arbitrary later host/helper outcomes. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => BlockInvariant x specs bid ir
      | .stmts _ => True := by
  induction reach with
  | entry =>
    apply Or.inr
    change _ ∧ _
    exact ⟨rfl, MachineInputRegister.initial x⟩
  | body => exact Or.inr trivial
  | plain => exact Or.inr trivial
  | syscall => exact Or.inr trivial
  | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero zero)
      · exact Or.inr (transfer layout held found run jump target)
    · exact Or.inl zero

/-- At every reached entry block after the parser loop, register 6 is the
actual original instruction trailer pointer. The loop bound and all helper
return values were proved above. -/
theorem reached_trailer {x : LowerObservation.Input} {specs ixLen f fc saved bid ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (notZero : bid ≠ 0) (notLoop : bid ≠ 2) (notStep : bid ≠ 4) :
    ir.vregs 6 = afterAccsPtr x.ptr specs := by
  rcases reached layout reach with impossible | result
  · exact False.elim (impossible rfl)
  · simpa only [BlockInvariant, notZero, notLoop, notStep, ↓reduceIte] using result

end VaultV1.Proofs.MachineCursorInvariant
