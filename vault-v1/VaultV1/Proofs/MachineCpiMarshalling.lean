import VaultV1.Proofs.MachineCpiRouteCertificate
import VaultV1.Proofs.CreateMarshalling

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
namespace VaultV1.Proofs.MachineCpiMarshalling
open ArtifactMachine MachineCpiRouteCertificate

/-! Exact execution of the optimized creation marshalling instructions. These
lemmas derive the source-built memory image, rather than assuming it at the
native call. Entry-register provenance and reachability are composed separately.
No native syscall outcome is assumed by the marshalling execution. -/

def allocatePrefix : List Stmt :=
  [.stackAddr 557 (-168), .stackAddr 559 (-56), .stackAddr 561 (-16),
   .storeStack .b8 (-16) 534, .storeStackImm .b8 (-8) 3,
   .storeStackImm .b4 (-56) 8, .stackAddr 565 (-52),
   .storeStackImm .b8 (-52) 144, .stackAddr 566 (-128),
   .storeStack .b8 (-128) 543, .storeStackImm .b1 (-120) 1,
   .storeStackImm .b1 (-119) 1, .stackAddr 570 (-112),
   .call none "fn_3_" #[570,5],
   .storeStack .b8 (-168) 309, .storeStack .b8 (-160) 566,
   .storeStackImm .b8 (-152) 1, .storeStack .b8 (-144) 559,
   .storeStackImm .b8 (-136) 12]

theorem allocate_actual : allocateBlock.stmts.toList = allocatePrefix ++
    [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

private theorem writeU8_state (s : SvmState) (p : Ptr) (v : UInt8) :
    s.writeU8 p v = { s with mem := storeBytes s.mem p .b1 v.toUInt64 } := by
  exact congrArg (fun mem => { s with mem }) (svmState_writeU8_eq_storeBytes s p v)

private theorem writeU32_state (s : SvmState) (p : Ptr) (v : UInt32) :
    s.writeU32 p v = { s with mem := storeBytes s.mem p .b4 v.toUInt64 } := by
  exact congrArg (fun mem => { s with mem }) (svmState_writeU32_eq_storeBytes s p v)

/-- Every byte at Allocate's native-call boundary is the actual source
marshalling image. This also establishes unchanged runtime metadata. -/
theorem allocate_image (ir : IRState) (env : SvmMeta) (fuel : Nat)
    (system : Ptr) (vaultKey : ir.vregs 543 = ir.vregs 5 + 8)
    (systemKey : ir.vregs 309 = system + 8) :
    (evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem (fuel + 1)
      allocatePrefix ir env).map (fun p => (p.1.mem, p.2)) =
    some ((Create.allocationState (SvmState.ofMemMeta ir.mem env) system
      (ir.vregs 5) (ir.vregs 534) (ir.stackPtr - 168)).mem, env) := by
  simp +decide [allocatePrefix, evalIRProgStmts_cons_eq, evalIRProgStmts_nil,
    MachineWriteInfoExecution.actual_helper,
    MachineWriteInfoExecution.execute_one, evalIRStmt, IRState.setVReg, IRState.setMem,
    Create.allocationState, Create.signerState, Create.metaState, Create.infoState,
    Create.instructionState, SourceMemory.writeU64_state, writeU8_state, writeU32_state,
    SourceAccountInfo.infoMemory, svmState_readU64_eq_loadBytes, SvmState.readU8,
    SvmState.ofMemMeta, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset, ABI.accDataLenOffset,
    ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset,
    ABI.accLamportsOffset, stateSize, signExt16, signExt32, vaultKey, systemKey,
    UInt64.sub_eq_add_neg, UInt64.add_assoc]
  rfl

def assignPrefix : List Stmt :=
  [.storeStack .b8 (-16) 534, .storeStackImm .b8 (-8) 3,
   .storeStackImm .b4 (-56) 1, .call none "fn_4_" #[565,212],
   .storeStack .b8 (-128) 543, .storeStackImm .b1 (-120) 1,
   .storeStackImm .b1 (-119) 1, .call none "fn_3_" #[570,5],
   .storeStack .b8 (-168) 309, .storeStack .b8 (-160) 566,
   .storeStackImm .b8 (-152) 1, .storeStack .b8 (-144) 559,
   .storeStackImm .b8 (-136) 36]

theorem assign_actual : assignBlock.stmts.toList = assignPrefix ++
    [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

/-- Assign's sequential program-key copy and account-info writer match source
semantics even with overlapping pointers. Native host execution is separate. -/
theorem assign_image (ir : IRState) (env : SvmMeta) (fuel : Nat)
    (system : Ptr) (vaultKey : ir.vregs 543 = ir.vregs 5 + 8)
    (systemKey : ir.vregs 309 = system + 8)
    (copyPtr : ir.vregs 565 = ir.stackPtr - 52)
    (infoPtr : ir.vregs 570 = ir.stackPtr - 112)
    (metaPtr : ir.vregs 566 = ir.stackPtr - 128)
    (dataPtr : ir.vregs 559 = ir.stackPtr - 56) :
    (evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem (fuel + 1)
      assignPrefix ir env).map (fun p => (p.1.mem, p.2)) =
    some ((Create.assignmentState (SvmState.ofMemMeta ir.mem env) system
      (ir.vregs 5) (ir.vregs 212) (ir.vregs 534) (ir.stackPtr - 168)).mem, env) := by
  simp +decide [assignPrefix, evalIRProgStmts_cons_eq, evalIRProgStmts_nil,
    MachineWriteInfoExecution.actual_helper, MachineWriteInfoExecution.execute_one,
    MachinePubkeyCopyExecution.actual_helper, MachinePubkeyCopyExecution.execute_one,
    evalIRStmt, IRState.setMem,
    Create.assignmentState, Create.signerState, Create.metaState, Create.infoState,
    Create.instructionState, Create.copied,
    SourceMemory.writeU64_state, writeU8_state, writeU32_state,
    SourceAccountInfo.infoMemory, MachinePubkeyCopyExecution.copyMemory,
    svmState_readU64_eq_loadBytes, SvmState.readU8,
    SvmState.ofMemMeta, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset, ABI.accDataLenOffset,
    ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset,
    ABI.accLamportsOffset, signExt16, signExt32, vaultKey, systemKey,
    copyPtr, infoPtr, metaPtr, dataPtr, UInt64.sub_eq_add_neg, UInt64.add_assoc]
  rfl

end VaultV1.Proofs.MachineCpiMarshalling
