import VaultV1.Proofs.SourceInstructionsMetas
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceInstructionsMetas
namespace VaultV1.Proofs.SourceInstructionsMetasRejected

theorem rejects_program (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (_h183 : env.vars 183 = some (.scalar bytes))
    (_h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (_h132 : env.vars 132 = some (.scalar keyA))
    (_h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (_h26 : env.vars 26 = some (.scalar 1))
    (_h28 : env.vars 28 = some (.scalar 0))
    (_h19 : env.vars 19 = some (.scalar 1))
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (_h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) ≠ readPubkey s programId)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidArgument,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_ne s _ _ program
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h211,h106,h154] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,
            h219,h211,h106] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) programResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_flagA (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (_h132 : env.vars 132 = some (.scalar keyA))
    (_h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (_h19 : env.vars 19 = some (.scalar 1))
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h26,h28,h120] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,
            h219,h211,h106] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,flagA,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,↓reduceIte]

theorem rejects_equalA (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (_h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (_h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) ≠ readPubkey s keyA)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  have equalAResult := SourcePubkeyEq.result_of_ne s _ _ equalA
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h132,h26,h28,h19,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h219,h211,h106,h132] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) equalAResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,flagA,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_flagB (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (_h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) = readPubkey s keyA)
    (flagB : s.mem (bytes + start + 132) &&& 1 = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  have equalAResult := SourcePubkeyEq.result_of_equal s _ _ equalA
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h132,h26,h28,h19,h120] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h219,h211,h106,h132] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,equalAResult,flagA,flagB,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_equalB (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (_h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) = readPubkey s keyA)
    (flagB : s.mem (bytes + start + 132) &&& 1 ≠ 0)
    (equalB : readPubkey s (bytes + start + 132 + 1) ≠ readPubkey s keyB)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  have equalAResult := SourcePubkeyEq.result_of_equal s _ _ equalA
  have equalBResult := SourcePubkeyEq.result_of_ne s _ _ equalB
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h132,h133,h26,h28,h19,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h219,h211,h106,h132,h133] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) equalBResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,equalAResult,flagA,flagB,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_flagC (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (_h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) = readPubkey s keyA)
    (flagB : s.mem (bytes + start + 132) &&& 1 ≠ 0)
    (equalB : readPubkey s (bytes + start + 132 + 1) = readPubkey s keyB)
    (flagC : s.mem (bytes + start + 165) &&& 1 = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  have equalAResult := SourcePubkeyEq.result_of_equal s _ _ equalA
  have equalBResult := SourcePubkeyEq.result_of_equal s _ _ equalB
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h132,h133,h26,h28,h19,h120] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h219,h211,h106,h132,h133] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,equalAResult,equalBResult,flagA,flagB,flagC,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_equalC (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (bytes + (start + 264))))
    (h183 : env.vars 183 = some (.scalar bytes))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (_h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (_h154 : env.vars 154 = some (.scalar Err.invalidArgument))
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) = readPubkey s keyA)
    (flagB : s.mem (bytes + start + 132) &&& 1 ≠ 0)
    (equalB : readPubkey s (bytes + start + 132 + 1) = readPubkey s keyB)
    (flagC : s.mem (bytes + start + 165) &&& 1 ≠ 0)
    (equalC : readPubkey s (bytes + start + 165 + 1) ≠ readPubkey s keyC)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have programResult := SourcePubkeyEq.result_of_equal s _ _ program
  have equalAResult := SourcePubkeyEq.result_of_equal s _ _ equalA
  have equalBResult := SourcePubkeyEq.result_of_equal s _ _ equalB
  have equalCResult := SourcePubkeyEq.result_of_ne s _ _ equalC
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h219,h183,h206,h211,h106,h132,h133,h137,h26,h28,h19,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h219,h211,h106,h132,h133,h137] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) equalCResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,programResult,equalAResult,equalBResult,flagA,flagB,flagC,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        byte_and_one,UInt8.toUInt64_inj,↓reduceIte]

end VaultV1.Proofs.SourceInstructionsMetasRejected
