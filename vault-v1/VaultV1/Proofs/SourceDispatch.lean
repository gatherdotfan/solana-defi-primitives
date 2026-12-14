import VaultV1.Proofs.SourceHelpers
import VaultV1.Proofs.Withdrawal
import LeanSVM.Compiler.EntrypointSemantics

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceDispatch
open SourceHelpers

def instructionCursor (mem : UInt64 → UInt8) (input : Ptr) : Ptr :=
  skipValue mem (loadBytes mem input .b8).toNat (input + 8)

/-- Actual extracted entrypoint: empty instruction bytes return a program error,
including arbitrary account traversal and its outlined helper calls. -/
theorem empty_halts (x : Input)
    (empty : loadBytes x.initMem (instructionCursor x.initMem x.ptr) .b8 = 0) :
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x
      ⟨Err.invalidInstructionData, x.initMem, { x.hostState with stackSp := x.initStackSp - 448 }⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step .jpDef ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letCall rfl) ?_
  refine steps_trans (skipAccounts_returns _ _ rfl _ _ 13 _ _ _) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  change MonoStepStar _ _ (.running (.cases 20 _ _) _ _ _) _
  have allOnes (w : UInt64) : w &&& 18446744073709551615 = w := by
    apply UInt64.toNat_inj.mp
    change w.toNat &&& (2 ^ 64 - 1) = w.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt w.toNat_lt]
  simp only [allOnes]
  change loadBytes x.initMem (skipValue x.initMem (loadBytes x.initMem x.ptr .b8).toNat (x.ptr + 8)) .b8 = 0 at empty
  rw [empty]
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- The matching source error path, using the same actual account traversal. -/
theorem empty_source (input : Ptr) (s : SvmState)
    (empty : loadBytes s.mem (instructionCursor s.mem input) .b8 = 0) :
    entrypoint input s = .err Err.invalidInstructionData (Withdrawal.workspaceState s) := by
  have skip := skipAccounts_source ((Withdrawal.workspaceState s).readU64 input).toNat
    ((Withdrawal.workspaceState s).readU64 input) rfl
    (input + 8) (Withdrawal.workspaceState s)
  have emptyRead : (Withdrawal.workspaceState s).readU64
      (skipValue (Withdrawal.workspaceState s).mem ((Withdrawal.workspaceState s).readU64 input).toNat (input + 8)) = 0 := by
    simpa only [svmState_readU64_eq_loadBytes, Withdrawal.workspaceState, instructionCursor] using empty
  simp only [entrypoint, stackAlloc, rawStackAlloc, workspaceSize, Bind.bind, SolanaM.bind]
  change (do
    let (ix, _) ← Input.parse0 input
    SolanaM.require (ix.len >= 1) Err.invalidInstructionData
    let opcode ← loadU8 ix.ptr
    SolanaM.require (opcode <= 1) Err.invalidInstructionData
    if opcode == 0 then createVaultAt (Withdrawal.workspacePointer s) input
    else if opcode == 1 then withdrawAt (Withdrawal.workspacePointer s) input
    else SolanaM.fail Err.invalidInstructionData) (Withdrawal.workspaceState s) = _
  simp [Input.parse0, Input.numAccounts, Input.firstAccount, rawLoadU64, Bind.bind,
    SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, skip, emptyRead]

/-- Pointwise source-to-extracted-Mono correspondence for the complete empty-input
execution, with no success or halting assumption. -/
theorem empty_correspondence (x : Input) (s : SvmState)
    (inputRep : EntrypointSemantics.InputRep x s)
    (empty : loadBytes s.mem (instructionCursor s.mem x.ptr) .b8 = 0) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  have halt := empty_halts x (by simpa only [inputRep.1] using empty)
  refine ⟨_, halt, ?_⟩
  rw [SolanaM.runEntry, empty_source x.ptr s empty]
  apply EntrypointSemantics.OutputRep.of_exact
  · rfl
  · simp only [Withdrawal.workspacePointer, workspaceSize,
      SvmState.toMeta, inputRep.2.1, inputRep.2.2]
  · exact inputRep.1

end VaultV1.Proofs.SourceDispatch
