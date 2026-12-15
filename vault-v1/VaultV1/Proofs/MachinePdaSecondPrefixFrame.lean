import VaultV1.Proofs.MachinePdaInterveningBlocks

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaSecondPrefixFrame
open ArtifactMachine

def safe (off : Int16) : Stmt → Bool
  | .storeStack .b8 writeOff _ => decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt))
  | .storeStackImm .b8 writeOff _ =>
      (writeOff != off) && decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt))
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => false
  | .call .. | .syscall .. => false
  | _ => true

theorem safe_transfer (off : Int16) (value : UInt64) (s : Stmt)
    (ok : safe off s = true) :
    MachinePdaLocalLengths.stepWord off (some value) s = some value := by
  cases s <;> simp [safe, MachinePdaLocalLengths.stepWord] at ok ⊢
  all_goals first | assumption | skip
  all_goals repeat' first | (split at ok) | (split)
  all_goals simp_all

theorem safe_step (off : Int16) (s : Stmt) (ir post : IRState)
    (ok : safe off s = true) (run : evalIRStmt s ir = some post) :
    loadBytes post.mem (post.stackPtr + signExt16 off) .b8 =
      loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 := by
  let value := loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8
  have held : MachinePdaLocalLengths.WordHold off (some value) ir := rfl
  have next := MachinePdaLocalLengths.step_sound off (some value) s ir post held run
  rw [safe_transfer off value s ok] at next
  exact next

theorem statements (off : Int16) (fuel : Nat) (ss : List Stmt)
    (ir post : IRState) (env final : SvmMeta)
    (all : ∀ s ∈ ss, safe off s = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir env =
      some (post,final)) :
    loadBytes post.mem (post.stackPtr + signExt16 off) .b8 =
      loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have first := all s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, safe off t = true :=
      fun t member => all t (List.mem_cons_of_mem _ member)
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [safe] at first
    | call => simp [safe] at first
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i intermediate stepRun
        exact (ih _ _ tail run).trans (safe_step off _ _ _ first stepRun)

def blockCheck (b : Block) : Bool :=
  if b.id == 294 then
    (b.stmts.toList.take 6).all (safe (-368)) &&
    (b.stmts.toList.take 6).all (safe (-360)) &&
    (match b.stmts.toList.drop 6 with
    | [.syscall _ "sol_try_find_program_address" args] =>
        args == #[503,258,445,505,501]
    | _ => false)
  else true

/-- The actual second Squads PDA block has exactly six prefix stores; every
one is disjoint from both namespace descriptor words. -/
theorem checked : program.entry.blocks.toList.all blockCheck = true := by
  decide +kernel

theorem block_prefix_preserves {b : Block} {fuel : Nat}
    {ir post : IRState} {env final : SvmMeta}
    (member : b ∈ program.entry.blocks.toList) (id : b.id = 294)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (b.stmts.toList.take 6) ir env = some (post,final)) :
    loadBytes post.mem (post.stackPtr - 368) .b8 =
      loadBytes ir.mem (ir.stackPtr - 368) .b8 ∧
    loadBytes post.mem (post.stackPtr - 360) .b8 =
      loadBytes ir.mem (ir.stackPtr - 360) .b8 := by
  have block := List.all_eq_true.mp checked b member
  simp only [blockCheck, id, beq_self_eq_true, ite_true, Bool.and_eq_true] at block
  have first := block.1.1
  have second := block.1.2
  constructor
  · have h := statements (-368) fuel (b.stmts.toList.take 6) ir post env final
      (List.all_eq_true.mp first) run
    simpa only [show signExt16 (-368) = -(368 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using h
  · have h := statements (-360) fuel (b.stmts.toList.take 6) ir post env final
      (List.all_eq_true.mp second) run
    simpa only [show signExt16 (-360) = -(360 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using h

def allowed : Stmt → Bool
  | .syscall _ sym args =>
      sym == "sol_try_find_program_address" && args == #[503,258,445,505,501]
  | s => safe (-368) s && safe (-360) s

theorem checked_allowed : program.entry.blocks.toList.all (fun b =>
    if b.id == 294 then b.stmts.toList.all allowed else true) = true := by
  decide +kernel

theorem allowed_at {b : Block} (member : b ∈ program.entry.blocks.toList)
    (id : b.id = 294) (s : Stmt) (present : s ∈ b.stmts.toList) :
    allowed s = true := by
  have block := List.all_eq_true.mp checked_allowed b member
  have all : b.stmts.toList.all allowed = true := by simpa [id] using block
  exact List.all_eq_true.mp all s present

theorem allowed_plain {s : Stmt} {ir post : IRState}
    (ok : allowed s = true) (run : evalIRStmt s ir = some post) :
    safe (-368) s = true ∧ safe (-360) s = true := by
  cases s <;> simp only [allowed] at ok
  all_goals try (simp [evalIRStmt] at run)
  all_goals exact Bool.and_eq_true_iff.mp ok

end VaultV1.Proofs.MachinePdaSecondPrefixFrame
