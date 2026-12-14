import VaultV1.Proofs.MachineTrailerReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineProgramPointerSeeds
open ArtifactMachine

def lengthBlock : Block :=
  {id := 107, stmts := #[.load .b8 190 180 0, .load .b1 191 0 8, .constImm 192 17179869184],
   term := .brCmpImm .ne 191 255 326 #[192] 110 #[]}
def pointerBlock : Block :=
  {id := 126, stmts := #[.binImm .add64 211 180 8, .binOp .add64 212 211 190, .load .b1 213 180 8],
   term := .brCmpImm .ne 213 0 326 #[19] 128 #[]}

theorem actual_length : findBlock? program.entry.blocks.toList 107 = some lengthBlock := rfl
theorem actual_pointer : findBlock? program.entry.blocks.toList 126 = some pointerBlock := rfl

private theorem trailer {x : LowerObservation.Input} {specs ixLen f fc saved bid ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (fact : (171 : VReg) ∈ MachineSlotCertificate.facts bid) :
    ir.vregs 180 = afterAccsPtr x.ptr specs := by
  rcases MachineTrailerReach.reached layout reach with impossible | result
  · exact False.elim (impossible rfl)
  · have value := result 171 (by simp) fact
    simpa [MachineTrailerReach.pointerReg] using value

/-- The actual instruction-length load reads the original serialized trailer;
all earlier parser operations are proved read-only. -/
theorem length_value {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 107) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      lengthBlock.stmts.toList ir env = some (post, final)) : post.vregs 190 = ixLen := by
  have pointer := trailer layout reach (by decide +kernel)
  have memory : ir.mem = x.initMem := by
    rcases MachineParserMemory.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result rfl
  simp only [lengthBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  change Proofs.loadBytes ir.mem (ir.vregs 180 + Proofs.signExt16 0) .b8 = ixLen
  rw [memory, pointer, show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero]
  have length := layout.ixLenEq
  rw [svmState_readU64_eq_loadBytes] at length
  exact length

/-- Actual arithmetic at the creation parser computes the original program-id
pointer from the proved trailer and instruction length. -/
theorem pointer_value {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 126) ir env)
    (length : ir.vregs 190 = ixLen)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      pointerBlock.stmts.toList ir env = some (post, final)) :
    post.vregs 212 = afterAccsPtr x.ptr specs + 8 + ixLen := by
  have pointer := trailer layout reach (by decide +kernel)
  simp only [pointerBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  change (ir.vregs 180 + 8) + ir.vregs 190 = _
  rw [pointer, length]

end VaultV1.Proofs.MachineProgramPointerSeeds
