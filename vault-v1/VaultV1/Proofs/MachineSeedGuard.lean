import VaultV1.Proofs.MachineSeedPreparation

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSeedGuard
open ArtifactMachine MachineFrameGeometry MachinePdaDescriptors MachineSeedPreparation
set_option maxRecDepth 4096

theorem image (ir post : IRState) (env final : SvmMeta) (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiSystemGuard.allocateGuard.stmts.toList ir env = some (post,final)) :
    post.mem = (guardState (SvmState.ofMemMeta ir.mem env) ir.stackPtr (ir.vregs 536)).mem := by
  simp +decide [MachineCpiSystemGuard.allocateGuard, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt, IRState.setVReg, IRState.setMem] at run
  rcases run with ⟨rfl,rfl⟩
  simp only [guardState,SourceMemory.writeU64_state, SvmState.ofMemMeta,
    show signExt16 (-224) = -(224 : UInt64) by decide,
    show signExt16 (-216) = -(216 : UInt64) by decide,
    show signExt32 1 = 1 by decide,UInt64.add_neg_eq_sub]

/-- The actual stores in block 302 extend the visible PDA seeds with the
checked workspace bump pointer and length one. -/
theorem output {x : LowerObservation.Input} {f fc saved ir env fuel post final}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 302) ir env)
    (visible : RefBytesVisible (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env)
      (x.initStackSp - 256) 2)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiSystemGuard.allocateGuard.stmts.toList ir env = some (post,final)) :
    RefBytesVisible (privateRegion x.initStackSp) (SvmState.ofMemMeta post.mem final)
      (x.initStackSp - 256) 3 := by
  have stack : ir.stackPtr = x.initStackSp := by
    rcases MachineReach.shape reach with ⟨_,_,_,_,value⟩ | ⟨_,_,impossible,_,_,_⟩
    · exact value
    · omega
  have bump : ir.vregs 536 = x.initStackSp - 176 := by
    rcases MachineRegisterCertificate.reached MachineRegisterTable.checked reach with impossible | result
    · exact False.elim (impossible rfl)
    · have value := result (.stackBase 536 (-176)) (by decide +kernel)
      change ir.vregs 536 = ir.stackPtr + signExt16 (-176) at value
      simpa only [stack, show signExt16 (-176) = -(176 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using value
  have memory := image ir post env final fuel run
  rw [stack,bump] at memory
  have result := guard_references x.initStackSp room (SvmState.ofMemMeta ir.mem env) visible
  simp only [RefBytesVisible, svmState_readU64_eq_loadBytes] at result ⊢
  simpa only [SvmState.ofMemMeta, memory] using result

end VaultV1.Proofs.MachineSeedGuard
