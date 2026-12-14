import VaultV1.Proofs.MachineExactCount
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineTrailerSeeds
open ArtifactMachine MachineCursorChain MachineSlotSeeds

private theorem original_memory {x : LowerObservation.Input} {f fc saved bid ir env}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (parser : MachineParserMemory.parserBlock bid = true) : ir.mem = x.initMem := by
  rcases MachineParserMemory.reached reach with impossible | result
  · exact False.elim (impossible rfl)
  · exact result parser

/-- The guarded three-account chain reaches the true trailer with zero
remaining accounts. This rules out the parser's generic fallback loop. -/
theorem three {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 19) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      blockThree.stmts.toList ir env = some (post, final)) :
    post.mem = x.initMem ∧ post.vregs 36 = afterAccsPtr x.ptr specs ∧ post.vregs 37 = 0 := by
  have count : specs.length = 3 ∧ ir.vregs 31 = 3 := by
    rcases MachineExactCount.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result.2.1 rfl
  have memory := original_memory reach (by rfl)
  have current : ValidSerializedInput ({mem := ir.mem} : SvmState) x.ptr specs ixLen := by rw [memory]; exact layout
  have first := MachineFirstAccount.reached_first reach (by decide) specs
  change evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
    (chain 5 [34,35,36] ++ [Stmt.binImm .add64 37 31 (-3)]) ir env = some (post, final) at run
  rw [eval_append] at run
  split at run
  · cases run
  · rename_i mid host prefixRun
    have parsed := executes [34,35,36] 5 fuel x.ptr specs ixLen 0 ir mid env host current
      (by simp [count.1]) first prefixRun
    obtain ⟨rfl,rfl⟩ := parsed
    simp only [evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
    cases run
    refine ⟨memory, ?_, ?_⟩
    · simp [chainState, IRState.setVReg, afterAccsPtr, count.1]
    · simp only [chainState, IRState.setVReg, show (31 == 36) = false by rfl,
        show (31 == 35) = false by rfl, show (31 == 34) = false by rfl,
        show (37 == 37) = true by rfl, Bool.false_eq_true, ↓reduceIte, count.2]
      rfl

/-- The guarded eight-account chain likewise reaches the original trailer
with zero remaining accounts, for existing as well as fresh account data. -/
theorem eight {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 102) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      blockEight.stmts.toList ir env = some (post, final)) :
    post.mem = x.initMem ∧ post.vregs 178 = afterAccsPtr x.ptr specs ∧ post.vregs 179 = 0 := by
  have count : specs.length = 8 ∧ ir.vregs 168 = 8 := by
    rcases MachineExactCount.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result.2.2.2 rfl
  have memory := original_memory reach (by rfl)
  have current : ValidSerializedInput ({mem := ir.mem} : SvmState) x.ptr specs ixLen := by rw [memory]; exact layout
  have first := MachineFirstAccount.reached_first reach (by decide) specs
  change evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
    (chain 5 [171,172,173,174,175,176,177,178] ++ [Stmt.binImm .add64 179 168 (-8)]) ir env = some (post, final) at run
  rw [eval_append] at run
  split at run
  · cases run
  · rename_i mid host prefixRun
    have parsed := executes [171,172,173,174,175,176,177,178] 5 fuel x.ptr specs ixLen 0 ir mid env host current
      (by simp [count.1]) first prefixRun
    obtain ⟨rfl,rfl⟩ := parsed
    simp only [evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
    cases run
    refine ⟨memory, ?_, ?_⟩
    · simp [chainState, IRState.setVReg, afterAccsPtr, count.1]
    · simp [chainState, IRState.setVReg, count.2]
      rfl

end VaultV1.Proofs.MachineTrailerSeeds
