import VaultV1.Proofs.SourceInstructionsModel
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsKey

theorem accepts (s : SvmState) (sp account : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (marker : s.mem account = ABI.nonDupMarker)
    (w0 : s.readU64 (account + 8) = 0x66d17b1817d5a706)
    (w1 : s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35)
    (w2 : s.readU64 (account + 8 + 16) = 0xa57556218fc624c1)
    (w3 : s.readU64 (account + 8 + 24) = 0x000000085fcbbadb)
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1144 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1113 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 148 = some (.scalar (account + 8)) ∧
      next.vars 154 = some (.scalar Err.invalidArgument) ∧
      next.vars 161 = some (.scalar 16) ∧
      next.vars 168 = some (.scalar 24) ∧
      next.vars 172 = some .erased ∧
      (∀ v, v < 144 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
      | exact .refl _
      | refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            h57,h143,h73,h11] <;> rfl)) ?_
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
          ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
          marker,w0,w1,w2,w3,boolW,beq_iff_eq,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 144 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 144 ∧ v ≠ 145 ∧ v ≠ 146 ∧ v ≠ 147 ∧ v ≠ 148 ∧
          v ≠ 149 ∧ v ≠ 150 ∧ v ≠ 151 ∧ v ≠ 152 ∧ v ≠ 153 ∧
          v ≠ 154 ∧ v ≠ 155 ∧ v ≠ 156 ∧ v ≠ 157 ∧ v ≠ 158 ∧
          v ≠ 159 ∧ v ≠ 160 ∧ v ≠ 161 ∧ v ≠ 162 ∧ v ≠ 163 ∧
          v ≠ 164 ∧ v ≠ 165 ∧ v ≠ 166 ∧ v ≠ 167 ∧ v ≠ 168 ∧
          v ≠ 169 ∧ v ≠ 170 ∧ v ≠ 171 ∧ v ≠ 172 ∧ v ≠ 173 ∧
          v ≠ 174 :=
        ⟨neq 144 (by decide), neq 145 (by decide), neq 146 (by decide), neq 147 (by decide),
          neq 148 (by decide), neq 149 (by decide), neq 150 (by decide), neq 151 (by decide),
          neq 152 (by decide), neq 153 (by decide), neq 154 (by decide), neq 155 (by decide),
          neq 156 (by decide), neq 157 (by decide), neq 158 (by decide), neq 159 (by decide),
          neq 160 (by decide), neq 161 (by decide), neq 162 (by decide), neq 163 (by decide),
          neq 164 (by decide), neq 165 (by decide), neq 166 (by decide), neq 167 (by decide),
          neq 168 (by decide), neq 169 (by decide), neq 170 (by decide), neq 171 (by decide),
          neq 172 (by decide), neq 173 (by decide), neq 174 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

theorem rejects_marker (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (marker : s.mem account ≠ ABI.nonDupMarker)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h143,h73,h72] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.byte_mask,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,
        boolW,beq_iff_eq,
        (show (255 : UInt64) &&& 255 = ABI.nonDupMarker.toUInt64 by decide),
        UInt8.toUInt64_inj,marker,↓reduceIte]

theorem rejects_word0 (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (marker : s.mem account = ABI.nonDupMarker)
    (w0 : s.readU64 (account + 8) ≠ 0x66d17b1817d5a706)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidArgument,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h143,h73,h11] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        marker,w0,boolW,beq_iff_eq,↓reduceIte]

theorem rejects_word1 (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (marker : s.mem account = ABI.nonDupMarker)
    (w0 : s.readU64 (account + 8) = 0x66d17b1817d5a706)
    (w1 : s.readU64 (account + 8 + 8) ≠ 0xc0c2fd5504d4da35)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidArgument,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h143,h73,h11] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        marker,w0,w1,boolW,beq_iff_eq,↓reduceIte]

theorem rejects_word2 (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (marker : s.mem account = ABI.nonDupMarker)
    (w0 : s.readU64 (account + 8) = 0x66d17b1817d5a706)
    (w1 : s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35)
    (w2 : s.readU64 (account + 8 + 16) ≠ 0xa57556218fc624c1)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidArgument,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h143,h73,h11] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        marker,w0,w1,w2,boolW,beq_iff_eq,↓reduceIte]

theorem rejects_word3 (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (marker : s.mem account = ABI.nonDupMarker)
    (w0 : s.readU64 (account + 8) = 0x66d17b1817d5a706)
    (w1 : s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35)
    (w2 : s.readU64 (account + 8 + 16) = 0xa57556218fc624c1)
    (w3 : s.readU64 (account + 8 + 24) ≠ 0x000000085fcbbadb)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidArgument,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h57,h143,h73,h11] <;> rfl)) ?_
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        marker,w0,w1,w2,w3,boolW,beq_iff_eq,↓reduceIte]

end VaultV1.Proofs.SourceInstructionsKey
