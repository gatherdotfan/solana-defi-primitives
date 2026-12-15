import VaultV1.Proofs.MachineSeedGuard
import VaultV1.Proofs.MachineAssignLengthReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineSeedMarshallingFrame
open ArtifactMachine MachineFrameGeometry MachineCpiMarshalling
set_option maxRecDepth 4096

private theorem geometry (sp : UInt64) (room : 568 ≤ sp.toNat) :
    (sp - 168).toNat + 168 < 2 ^ 64 ∧
    ∀ a, Buffer (sp - 256) 48 a → ¬ inSpan (sp - 168) 168 a := by
  have b : (sp - 168).toNat = sp.toNat - 168 := by
    simpa using MachineWriteInfoExecution.stack_byte_nat sp room 168 0 (by decide) (by decide)
  have d : (sp - 256).toNat = sp.toNat - 256 := by
    simpa using MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
  refine ⟨by rw [b]; have := sp.toNat_lt; omega, ?_⟩
  intro a inside covered
  change (sp - 256).toNat ≤ a.toNat ∧ a.toNat < (sp - 256).toNat + 48 at inside
  change (sp - 168).toNat ≤ a.toNat ∧ a.toNat < (sp - 168).toNat + 168 at covered
  rw [b] at covered
  rw [d] at inside
  omega

/-- Allocate's actual marshalling prefix preserves all seed descriptors. -/
theorem allocate_prefix {x : LowerObservation.Input} {f fc saved ir env post final fuel}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 304) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel allocatePrefix ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  cases fuel with
  | zero =>
    simp +decide [allocatePrefix, evalIRProgStmts_cons_eq, evalIRStmt,
      MachineWriteInfoExecution.actual_helper, evalIRProgBlocks] at run
  | succ fuel =>
    have image := MachineCpiMarshallingReach.allocate_from_reached_block reach fuel post final run
    obtain ⟨bound,separate⟩ := geometry x.initStackSp room
    intro a inside
    rw [image.1]
    exact Create.allocation_scratch_frame _ _ _ _ _ a bound (separate a inside)

/-- Assign's copied owner payload and AccountInfo stores preserve the same table. -/
theorem assign_prefix {x : LowerObservation.Input} {f fc saved ir env post final fuel}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 311) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel assignPrefix ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  cases fuel with
  | zero =>
    simp +decide [assignPrefix, evalIRProgStmts_cons_eq, evalIRStmt,
      MachinePubkeyCopyExecution.actual_helper, evalIRProgBlocks] at run
  | succ fuel =>
    have image := MachineCpiMarshallingReach.assign_from_reached_block reach fuel post final run
    obtain ⟨bound,separate⟩ := geometry x.initStackSp room
    intro a inside
    rw [image.1]
    exact Create.assignment_scratch_frame _ _ _ _ _ _ a bound (separate a inside)

/-- The complete actual Allocate block preserves all descriptors, including
native execution and runtime writeback. -/
theorem allocate_block {x : LowerObservation.Input} {specs ixLen fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : MachineAssignLengthReach.NativeCalls x)
    (reach : Reach program entryCert helperCerts x program.entry fc 0 saved (.block 304) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiRouteCertificate.allocateBlock.stmts.toList ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  have body := Reach.body reach MachineCpiRouteCertificate.actual_allocate
  rw [allocate_actual] at body run
  rw [MachineCpiPrefixReach.eval_append] at run
  cases first : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel allocatePrefix ir env with
  | none => simp only [first,Option.bind_none] at run; cases run
  | some pair =>
    rcases pair with ⟨middle,host⟩
    simp only [first,Option.bind_some] at run
    have firstFrame := allocate_prefix room reach first
    have atCall := MachineExecutionReach.executed_prefix fuel _ _ ir middle env host body first
    rw [evalIRProgStmts_cons_eq] at run
    dsimp only at run
    split at run
    · cases run
    · rename_i rv mem metadata called
      have secondFrame := MachineCpiDescriptorReach.allocate_preserves layout headroom room stackLow atCall
        (hosts _ _ _ _ _ _ _ _ atCall) rv mem metadata called
      rw [evalIRProgStmts_nil] at run
      cases run
      intro a inside
      exact (secondFrame a inside).trans (firstFrame a inside)

end VaultV1.Proofs.MachineSeedMarshallingFrame
