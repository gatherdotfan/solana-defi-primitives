import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationCount

/-- Every wrong creation account count is rejected identically by the public
source and actual extracted entrypoint, before account-policy validation. -/
theorem rejected_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput s input specs ixLen) (length : (1 : UInt64) ≤ ixLen)
    (count : specs.length ≠ 8)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  have num : s.readU64 input ≠ 8 := by
    rw [layout.numAccsEq]
    intro eq
    have natEq := congrArg UInt64.toNat eq
    change specs.length % 2 ^ 64 = 8 at natEq
    rw [Nat.mod_eq_of_lt layout.lenLt64] at natEq
    exact count natEq
  have numW : (Withdrawal.workspaceState s).readU64 input ≠ 8 := num
  have rejected : entrypoint input s = .err Err.notEnoughAccountKeys (Withdrawal.workspaceState s) := by
    rw [Dispatch.run_eq layout]
    simp only [length, opcode, ↓reduceIte]
    change createVaultAt (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s) = _
    simp [createVaultAt, Input.numAccounts, rawLoadU64, numW, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail]
  simp only [SolanaM.runEntry, rejected]
  have cursor := SourceLayout.instruction_cursor layout
  simp only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes] at cursor
  simp only [SvmState.readU8] at opcode
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
        cursor, layout.ixLenEq, opcode, length, num, boolW, beq_iff_eq]

end VaultV1.Proofs.SourceCreationCount
