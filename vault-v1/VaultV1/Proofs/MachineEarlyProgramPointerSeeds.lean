import VaultV1.Proofs.MachineTrailerReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineEarlyProgramPointerSeeds
open ArtifactMachine

def lengthBlock : Block :=
  {id := 24, stmts := #[.load .b8 48 38 0, .load .b1 49 0 8, .constImm 50 17179869184],
   term := .brCmpImm .ne 49 255 326 #[50] 27 #[]}
def pointerBlock : Block :=
  {id := 33, stmts := #[.binImm .add64 59 38 8, .binOp .add64 61 59 48, .load .b1 62 38 8],
   term := .brCmpImm .ne 62 1 326 #[19] 36 #[]}

theorem actual_length : findBlock? program.entry.blocks.toList 24 = some lengthBlock := rfl
theorem actual_pointer : findBlock? program.entry.blocks.toList 33 = some pointerBlock := rfl

private theorem trailer {x : LowerObservation.Input} {specs ixLen f fc saved bid ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (fact : (34 : VReg) ∈ MachineSlotCertificate.facts bid) :
    ir.vregs 38 = afterAccsPtr x.ptr specs := by
  rcases MachineTrailerReach.reached layout reach with impossible | result
  · exact False.elim (impossible rfl)
  · have value := result 34 (by simp) fact
    simpa [MachineTrailerReach.pointerReg] using value

/-- The actual instruction-length load reads the original serialized trailer;
all earlier parser operations are proved read-only. -/
theorem length_value {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 24) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      lengthBlock.stmts.toList ir env = some (post, final)) : post.vregs 48 = ixLen := by
  have pointer := trailer layout reach (by decide +kernel)
  have memory : ir.mem = x.initMem := by
    rcases MachineParserMemory.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result rfl
  simp only [lengthBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  change Proofs.loadBytes ir.mem (ir.vregs 38 + Proofs.signExt16 0) .b8 = ixLen
  rw [memory, pointer, show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero]
  have length := layout.ixLenEq
  rw [svmState_readU64_eq_loadBytes] at length
  exact length

/-- Actual arithmetic at the creation parser computes the original program-id
pointer from the proved trailer and instruction length. -/
theorem pointer_value {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 33) ir env)
    (length : ir.vregs 48 = ixLen)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      pointerBlock.stmts.toList ir env = some (post, final)) :
    post.vregs 61 = afterAccsPtr x.ptr specs + 8 + ixLen := by
  have pointer := trailer layout reach (by decide +kernel)
  simp only [pointerBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  change (ir.vregs 38 + 8) + ir.vregs 48 = _
  rw [pointer, length]

end VaultV1.Proofs.MachineEarlyProgramPointerSeeds
