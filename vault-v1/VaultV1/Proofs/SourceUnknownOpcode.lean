import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceDispatch
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceUnknownOpcode

/-- Actual extracted dispatcher rejects every unknown opcode before entering a
handler, even for arbitrary serialized bytes and arbitrary account traversal. -/
theorem halts (x : Input)
    (length : (1 : UInt64) ≤ loadBytes x.initMem (SourceDispatch.instructionCursor x.initMem x.ptr) .b8)
    (opcode : ¬ x.initMem (SourceDispatch.instructionCursor x.initMem x.ptr + 8) ≤ 1) :
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x
      ⟨Err.invalidInstructionData,x.initMem,{x.hostState with stackSp := x.initStackSp - 448}⟩ := by
  simp only [SourceDispatch.instructionCursor] at length opcode
  source_steps
  simp only [SourceHelpers.word_mask]
  change MonoStepStar _ _ (.running (.cases 20 _ _) _ _ _) _
  simp only [length, decide_true, boolW, ↓reduceIte]
  source_steps
  simp only [SourceHelpers.word_mask]
  change MonoStepStar _ _ (.running (.cases 27 _ _) _ _ _) _
  have byteLoad (p : Ptr) : loadBytes x.initMem p .b1 = (x.initMem p).toUInt64 := rfl
  simp only [byteLoad, SourceHelpers.byte_mask]
  have wordOpcode : ¬ (x.initMem (SourceHelpers.skipValue x.initMem (loadBytes x.initMem x.ptr .b8).toNat (x.ptr + 8) + 8)).toUInt64 ≤ (1 : UInt8).toUInt64 := by
    simp only [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64, UInt8.le_iff_toNat_le] at opcode ⊢
    change ¬ (x.initMem (SourceHelpers.skipValue x.initMem (loadBytes x.initMem x.ptr .b8).toNat
      (x.ptr + 8) + 8)).toNat ≤ 1 at opcode ⊢
    exact opcode
  simp only [wordOpcode, decide_false, boolW]
  source_steps

/-- The actual public source and its extracted dispatcher agree on unknown-opcode
rejection for every well-formed runtime serialization and compiler observation. -/
theorem correspondence (x : Input) (s : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen) (length : (1 : UInt64) ≤ ixLen)
    (opcode : ¬ s.readU8 (afterAccsPtr x.ptr specs + 8) ≤ 1) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  have cursor : SourceDispatch.instructionCursor x.initMem x.ptr = afterAccsPtr x.ptr specs := by
    rw [represented.1]
    exact SourceLayout.instruction_cursor layout
  have enough : (1 : UInt64) ≤ loadBytes x.initMem (SourceDispatch.instructionCursor x.initMem x.ptr) .b8 := by
    rw [cursor, represented.1, ← svmState_readU64_eq_loadBytes, layout.ixLenEq]
    exact length
  have invalid : ¬ x.initMem (SourceDispatch.instructionCursor x.initMem x.ptr + 8) ≤ 1 := by
    rw [cursor, represented.1]
    exact opcode
  have notCreate : s.readU8 (afterAccsPtr x.ptr specs + 8) ≠ 0 := by
    intro zero
    apply opcode
    rw [zero]
    decide
  have notWithdraw : s.readU8 (afterAccsPtr x.ptr specs + 8) ≠ 1 := by
    intro one
    apply opcode
    rw [one]
    decide
  have rejected := Dispatch.rejects_unknown layout notCreate notWithdraw
  refine ⟨_, halts x enough invalid, ?_⟩
  rw [SolanaM.runEntry, rejected]
  apply EntrypointSemantics.OutputRep.of_exact
  · rfl
  · simp only [Withdrawal.workspacePointer, workspaceSize, SvmState.toMeta,
      represented.2.1, represented.2.2]
  · exact represented.1

end VaultV1.Proofs.SourceUnknownOpcode
