import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationParser

structure Ready (env : MonoEnv) (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) : Prop where
  h12 : env.vars 12 = some (.scalar (accPtr input specs 0))
  h103 : env.vars 103 = some (.scalar 2)
  h109 : env.vars 109 = some .erased
  h28 : env.vars 28 = some (.scalar 0)
  h45 : env.vars 45 = some (.scalar (accPtr input specs 3))
  h19 : env.vars 19 = some (.scalar 1)
  h48 : env.vars 48 = some (.scalar (accPtr input specs 4))
  h51 : env.vars 51 = some (.scalar (accPtr input specs 5))
  h11 : env.vars 11 = some (.scalar 8)
  h57 : env.vars 57 = some (.scalar (accPtr input specs 7))
  h73 : env.vars 73 = some (.scalar 255)
  h72 : env.vars 72 = some (.scalar Err.invalidAccountData)
  h106 : env.vars 106 = some (.scalar (afterAccsPtr input specs + 8 + 2))
  h26 : env.vars 26 = some (.scalar 1)
  h54 : env.vars 54 = some (.scalar (accPtr input specs 6))
  h39 : env.vars 39 = some (.scalar (accPtr input specs 1))
  h42 : env.vars 42 = some (.scalar (accPtr input specs 2))
  h6 : env.vars 6 = some (.scalar (Withdrawal.workspacePointer s))
  h105 : env.vars 105 = some (.scalar (afterAccsPtr input specs + 8))

/-- The actual public entrypoint reaches the first policy check from valid
strict eight-account parsing. Every live pointer/value is derived from the
serialized input, and account memory is unchanged. -/
theorem prepares (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2) (count : specs.length = 8)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
    (nondup : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker) :
    ∃ env,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source (Input.ofSvmState input s s.stackSp 0 (fun _ => False)))
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,(Withdrawal.workspaceState s).toMeta,Withdrawal.workspacePointer s⟩) ∧
      Ready env s input specs := by
  have num : s.readU64 input = 8 := layout.numAccsEq.trans (by rw [count]; rfl)
  have cursor := SourceLayout.instruction_cursor layout
  simp only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes, num] at cursor
  have next0 : SourceHelpers.nextCursorValue s.mem (input + 8) = accPtr input specs 1 := by
    simpa only [SourceLayout.first_account] using SourceLayout.next_cursor layout (by omega : 0 < specs.length)
  have next1 := SourceLayout.next_cursor layout (by omega : 1 < specs.length)
  have next2 := SourceLayout.next_cursor layout (by omega : 2 < specs.length)
  have next3 := SourceLayout.next_cursor layout (by omega : 3 < specs.length)
  have next4 := SourceLayout.next_cursor layout (by omega : 4 < specs.length)
  have next5 := SourceLayout.next_cursor layout (by omega : 5 < specs.length)
  have next6 := SourceLayout.next_cursor layout (by omega : 6 < specs.length)
  have next7 := SourceLayout.next_cursor layout (by omega : 7 < specs.length)
  have end8 : accPtr input specs 8 = afterAccsPtr input specs := by
    change accPtr input specs 8 = accPtr input specs specs.length
    rw [count]
  have a0 := nondup 0 (by decide)
  have a1 := nondup 1 (by decide)
  have a2 := nondup 2 (by decide)
  have a3 := nondup 3 (by decide)
  have a4 := nondup 4 (by decide)
  have a5 := nondup 5 (by decide)
  have a6 := nondup 6 (by decide)
  have a7 := nondup 7 (by decide)
  simp only [SvmState.readU8] at opcode
  simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5 a6 a7
  refine ⟨?env, ?rest⟩
  case rest =>
    refine ⟨?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
            ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
            SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
            next0,next1,next2,next3,next4,next5,next6,next7,end8,cursor,layout.ixLenEq,opcode,
            a0,a1,a2,a3,a4,a5,a6,a7,boolW,beq_iff_eq]
    · constructor <;> simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff,
        ↓reduceIte, SourceLayout.first_account] <;> rfl

/-- The actual public parser also supplies the lexical insufficient-funds join. -/
theorem prepares_with_funds_join (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2) (count : specs.length = 8)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
    (nondup : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker) :
    ∃ env,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source (Input.ofSvmState input s s.stackSp 0 (fun _ => False)))
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,(Withdrawal.workspaceState s).toMeta,Withdrawal.workspacePointer s⟩) ∧
      Ready env s input specs ∧
      (∃ captured : MonoEnv,
        env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩) := by
  have num : s.readU64 input = 8 := layout.numAccsEq.trans (by rw [count]; rfl)
  have cursor := SourceLayout.instruction_cursor layout
  simp only [SourceDispatch.instructionCursor, ← svmState_readU64_eq_loadBytes, num] at cursor
  have next0 : SourceHelpers.nextCursorValue s.mem (input + 8) = accPtr input specs 1 := by
    simpa only [SourceLayout.first_account] using SourceLayout.next_cursor layout (by omega : 0 < specs.length)
  have next1 := SourceLayout.next_cursor layout (by omega : 1 < specs.length)
  have next2 := SourceLayout.next_cursor layout (by omega : 2 < specs.length)
  have next3 := SourceLayout.next_cursor layout (by omega : 3 < specs.length)
  have next4 := SourceLayout.next_cursor layout (by omega : 4 < specs.length)
  have next5 := SourceLayout.next_cursor layout (by omega : 5 < specs.length)
  have next6 := SourceLayout.next_cursor layout (by omega : 6 < specs.length)
  have next7 := SourceLayout.next_cursor layout (by omega : 7 < specs.length)
  have end8 : accPtr input specs 8 = afterAccsPtr input specs := by
    change accPtr input specs 8 = accPtr input specs specs.length
    rw [count]
  have a0 := nondup 0 (by decide)
  have a1 := nondup 1 (by decide)
  have a2 := nondup 2 (by decide)
  have a3 := nondup 3 (by decide)
  have a4 := nondup 4 (by decide)
  have a5 := nondup 5 (by decide)
  have a6 := nondup 6 (by decide)
  have a7 := nondup 7 (by decide)
  simp only [SvmState.readU8] at opcode
  simp only [SourceLayout.first_account, ABI.nonDupMarker] at a0 a1 a2 a3 a4 a5 a6 a7
  refine ⟨?env, ?rest⟩
  case rest =>
    refine ⟨?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [Input.ofSvmState, SourceHelpers.word_mask, SourceHelpers.byte_mask,
            ← svmState_readU64_eq_loadBytes, ← svmState_readU8_eq_loadBytes, SvmState.readU8,
            SourceHelpers.skipValue, UInt64.sub_self, UInt64.toNat_zero, num,
            next0,next1,next2,next3,next4,next5,next6,next7,end8,cursor,layout.ixLenEq,opcode,
            a0,a1,a2,a3,a4,a5,a6,a7,boolW,beq_iff_eq]
    · constructor <;> simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff,
        ↓reduceIte, SourceLayout.first_account] <;> rfl
    · exact ⟨⟨_,_⟩,rfl⟩

end VaultV1.Proofs.SourceCreationParser
