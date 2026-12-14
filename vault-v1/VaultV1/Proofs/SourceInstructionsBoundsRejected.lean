import VaultV1.Proofs.SourceInstructionsBounds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceInstructionsBounds
namespace VaultV1.Proofs.SourceInstructionsBoundsRejected

theorem rejects_minLength (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (_h103 : env.vars 103 = some (.scalar 2)) (_h19 : env.vars 19 = some (.scalar 1))
    (_h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : ¬ (4 ≤ length s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length] at minLength
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,

        boolW,
        minLength]

theorem rejects_currentBound (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (_h19 : env.vars 19 = some (.scalar 1))
    (_h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : ¬ (current s account < count s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,payload,data] at minLength currentBound
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        boolW,
        minLength,currentBound]

theorem rejects_tableBound (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (_h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : ¬ (tableEnd s account ≤ payload s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,tableEnd,payload,data] at minLength currentBound tableBound
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h19,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
        minLength,currentBound,tableBound]

theorem rejects_offsetLo (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (_h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : tableEnd s account ≤ payload s account)
    (offsetLo : ¬ (tableEnd s account ≤ offset s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,tableEnd,payload,offset,data] at minLength currentBound tableBound offsetLo
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h19,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
        minLength,currentBound,tableBound,offsetLo]

theorem rejects_offsetHi (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (_h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : tableEnd s account ≤ payload s account)
    (offsetLo : tableEnd s account ≤ offset s account)
    (offsetHi : ¬ (metasStart s account ≤ payload s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,tableEnd,payload,offset,metasStart,data] at minLength currentBound tableBound offsetLo offsetHi
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h19,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
        minLength,currentBound,tableBound,offsetLo,offsetHi]

theorem rejects_accountCount (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : tableEnd s account ≤ payload s account)
    (offsetLo : tableEnd s account ≤ offset s account)
    (offsetHi : metasStart s account ≤ payload s account)
    (accountCount : ¬ ((s.readU16 (data account + offset s account)).toUInt64 = 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,tableEnd,payload,offset,metasStart,data] at minLength currentBound tableBound offsetLo offsetHi accountCount
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h19,h11,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
        minLength,currentBound,tableBound,offsetLo,offsetHi,accountCount,beq_iff_eq,↓reduceIte]

theorem rejects_metasBound (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : tableEnd s account ≤ payload s account)
    (offsetLo : tableEnd s account ≤ offset s account)
    (offsetHi : metasStart s account ≤ payload s account)
    (accountCount : (s.readU16 (data account + offset s account)).toUInt64 = 8)
    (metasBound : ¬ (metasEnd s account + 34 ≤ payload s account))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [length,current,count,tableEnd,payload,offset,metasStart,metasEnd,data] at minLength currentBound tableBound offsetLo offsetHi accountCount metasBound
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h172,h103,h19,h11,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
        ← svmState_readU16_eq_loadBytes,half_mask,
        show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
        minLength,currentBound,tableBound,offsetLo,offsetHi,accountCount,metasBound,beq_iff_eq]

end VaultV1.Proofs.SourceInstructionsBoundsRejected
