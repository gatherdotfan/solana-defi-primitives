import VaultV1.Proofs.SourceCreationFront
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationFrontRejected

theorem writable (s : SvmState) (sp vault : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (writable : s.mem (vault + 2) = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        writable,↓reduceIte]

theorem signer_a (s : SvmState) (sp vault keyA : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,↓reduceIte]

theorem signer_b (s : SvmState) (sp vault keyA keyB : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0)
    (signerB : s.mem (keyB + 1) = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19, h48] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,signerB,↓reduceIte]

theorem signer_c (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0)
    (signerB : s.mem (keyB + 1) ≠ 0)
    (signerC : s.mem (keyC + 1) = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.missingRequiredSignature,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19, h48, h51] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,signerB,signerC,↓reduceIte]

theorem equal_ab (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0)
    (signerB : s.mem (keyB + 1) ≠ 0)
    (signerC : s.mem (keyC + 1) ≠ 0)
    (ab : readPubkey s (keyA + 8) = readPubkey s (keyB + 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have abValue := SourcePubkeyEq.result_of_equal s _ _ ab
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19, h48, h51, h11, h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,signerB,signerC,abValue,↓reduceIte]

theorem equal_ac (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0)
    (signerB : s.mem (keyB + 1) ≠ 0)
    (signerC : s.mem (keyC + 1) ≠ 0)
    (ab : readPubkey s (keyA + 8) ≠ readPubkey s (keyB + 8))
    (ac : readPubkey s (keyA + 8) = readPubkey s (keyC + 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have abValue := SourcePubkeyEq.result_of_ne s _ _ ab
  have acValue := SourcePubkeyEq.result_of_equal s _ _ ac
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19, h48, h51, h11, h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) abValue _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,signerB,signerC,acValue,↓reduceIte]

theorem equal_bc (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0)
    (signerB : s.mem (keyB + 1) ≠ 0)
    (signerC : s.mem (keyC + 1) ≠ 0)
    (ab : readPubkey s (keyA + 8) ≠ readPubkey s (keyB + 8))
    (ac : readPubkey s (keyA + 8) ≠ readPubkey s (keyC + 8))
    (bc : readPubkey s (keyB + 8) = readPubkey s (keyC + 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have abValue := SourcePubkeyEq.result_of_ne s _ _ ab
  have acValue := SourcePubkeyEq.result_of_ne s _ _ ac
  have bcValue := SourcePubkeyEq.result_of_equal s _ _ bc
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h12, h103, h109, h28, h45, h19, h48, h51, h11, h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) abValue _ _)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) acValue _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
        (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
        UInt8.toUInt64_inj,writable,signerA,signerB,signerC,bcValue,↓reduceIte]

end VaultV1.Proofs.SourceCreationFrontRejected
