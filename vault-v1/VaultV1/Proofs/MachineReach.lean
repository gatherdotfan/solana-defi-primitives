import VaultV1.Proofs.MachineFrameGeometry
import LeanSVM.Compiler.CertifiedAdmissibility
import LeanSVM.Compiler.LowerNarrowMask

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement ProgramEndToEnd LowerObservation
open ProgramCallRefinement LowerProofs CertifiedAdmissibility CompileProofs
namespace VaultV1.Proofs.MachineReach
open ArtifactMachine MachineFrameGeometry

theorem helper_leaf (f : Func) (member : f ∈ program.helpers.toList) : leafFunction f = true := by
  rw [← helper_functions] at member
  obtain ⟨fc, present, rfl⟩ := List.mem_map.mp member
  exact (helper_geometry fc present).2.2

private theorem return_stack (ir : IRState) (dst : Option VReg) (value : UInt64) (mem : UInt64 → UInt8) :
    (retState ir dst value mem).stackPtr = ir.stackPtr := by
  cases dst <;> rfl

private theorem statements_stack (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.stackPtr = ir.stackPtr := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    rfl
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at run
    cases s <;> dsimp only at run
    all_goals
      repeat' first
        | (split at run)
        | (cases run)
    all_goals first
      | exact (ih _ _ run).trans (by rfl)
      | exact (ih _ _ run).trans (by simp only [IRState.setVReg_stackPtr, IRState.setMem_stackPtr])
      | exact (ih _ _ run).trans (LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ ‹_›)

def leafLocation : Location → Prop
  | .block _ => True
  | .stmts ss => ss.all leafStatement = true

def Shape (x : Input) (f : Func) (fc : FuncCert) (depth : Nat)
    (saved : List (UInt64 × Nat × Nat)) (loc : Location) (ir : IRState) : Prop :=
  (f = program.entry ∧ fc = entryCert ∧ depth = 0 ∧ saved = [] ∧ ir.stackPtr = x.initStackSp) ∨
  (f ∈ program.helpers.toList ∧ fc ∈ helperCerts ∧ depth = 1 ∧
    saved = [(x.initStackSp, 448, 568)] ∧ ir.stackPtr = x.initStackSp + 4096 ∧ leafLocation loc)

/-- Actual IR reachability limits all helper invocations to depth one. The
statement-suffix invariant rules out nested calls from every reached helper. -/
theorem shape {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Shape x f fc depth saved loc ir := by
  induction reach with
  | entry =>
    left
    exact ⟨rfl, rfl, rfl, rfl, by simp only [initFuncIRState, bindParallelVals_stackPtr]⟩
  | @body f fc d saved bid ir env b previous found ih =>
    rcases ih with entry | ⟨mem, cert, depth, frames, stack, leaf⟩
    · exact Or.inl entry
    · right
      refine ⟨mem, cert, depth, frames, stack, ?_⟩
      exact List.all_eq_true.mp (helper_leaf f mem) b (List.mem_of_find?_eq_some found)
  | @plain f fc d saved s rest ir env post previous run ih =>
    have stack := LowerNarrowMask.evalIRStmt_stackPtr_eq s ir post run
    rcases ih with ⟨func, cert, depth, frames, old⟩ | ⟨mem, cert, depth, frames, old, leaf⟩
    · exact Or.inl ⟨func, cert, depth, frames, stack.trans old⟩
    · right
      refine ⟨mem, cert, depth, frames, stack.trans old, ?_⟩
      have fields : leafStatement s = true ∧ rest.all leafStatement = true := by
        simpa only [leafLocation, List.all_cons, Bool.and_eq_true] using leaf
      exact fields.2
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with ⟨func, cert, depth, frames, old⟩ | ⟨_, _, _, _, _, leaf⟩
    · exact Or.inl ⟨func, cert, depth, frames, (return_stack ir dst rv mem').trans old⟩
    · simp [leafLocation, leafStatement] at leaf
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, stack⟩ | ⟨_, _, _, _, _, leaf⟩
    · right
      refine ⟨List.mem_of_find?_eq_some found, cert, rfl, ?_, ?_, trivial⟩
      · rw [stack, entry_geometry.1, entry_geometry.2.1]
      · simp only [initFuncIRState, bindParallelVals_stackPtr, stack]
    · simp [leafLocation, leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with ⟨func, cert, depth, frames, stack⟩ | ⟨_, _, _, _, _, leaf⟩
    · exact Or.inl ⟨func, cert, depth, frames, (return_stack ir dst rv mem').trans stack⟩
    · simp [leafLocation, leafStatement] at leaf
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    have stack := statements_stack program solanaSyscallSem fuel b.stmts.toList ir post env env' run
    have bound : (bindBlockParams tb.params args post).stackPtr = ir.stackPtr := by
      simpa only [bindBlockParams, bindParallelVals_stackPtr] using stack
    rcases ih with ⟨func, cert, depth, frames, old⟩ | ⟨mem, cert, depth, frames, old, leaf⟩
    · exact Or.inl ⟨func, cert, depth, frames, bound.trans old⟩
    · exact Or.inr ⟨mem, cert, depth, frames, bound.trans old, trivial⟩

/-- Frame admissibility is derived at every reached location of the actual
optimized artifact. It is not assumed as a reachability constructor field. -/
theorem reached_frame {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (room : 4096 ≤ x.initStackSp.toNat) (limit : x.initStackSp.toNat + 4096 < 2 ^ 64)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    FrameAdmissible {x with privateRegion := privateRegion x.initStackSp} fc depth saved ir.stackPtr := by
  rcases shape reach with ⟨_, rfl, rfl, rfl, stack⟩ | ⟨_, cert, rfl, _, stack, _⟩
  · rw [stack]
    exact entry_frame x room
  · rw [stack]
    exact helper_frame x fc cert room limit saved

/-- Every actually reached syscall is in the entry frame; helper control flow
cannot conceal an additional host call or private spill frame. -/
theorem syscall_entry {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    f = program.entry ∧ fc = entryCert ∧ depth = 0 ∧ saved = [] ∧ ir.stackPtr = x.initStackSp := by
  rcases shape reach with entry | ⟨_, _, _, _, _, leaf⟩
  · exact entry
  · simp [leafLocation, leafStatement] at leaf

end VaultV1.Proofs.MachineReach
