import VaultV1.Proofs.SourceInstructionsBoundsStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsMetas

theorem byte_and_one (n : UInt8) : n.toUInt64 &&& 1 = (n &&& 1).toUInt64 := rfl

theorem accepts (s : SvmState) (sp bytes start keyA keyB keyC programId : Ptr)
    (env : MonoEnv) (kont : MonoKont)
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
    (program : readPubkey s (bytes + (start + 264)) = readPubkey s programId)
    (flagA : s.mem (bytes + start + 99) &&& 1 ≠ 0)
    (equalA : readPubkey s (bytes + start + 99 + 1) = readPubkey s keyA)
    (flagB : s.mem (bytes + start + 132) &&& 1 ≠ 0)
    (equalB : readPubkey s (bytes + start + 132 + 1) = readPubkey s keyB)
    (flagC : s.mem (bytes + start + 165) &&& 1 ≠ 0)
    (equalC : readPubkey s (bytes + start + 165 + 1) = readPubkey s keyC) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1066 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1019 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 223 = some (.scalar (bytes + start)) ∧
      next.vars 224 = some (.scalar 99) ∧
      next.vars 235 = some (.scalar 132) ∧
      next.vars 246 = some (.scalar 165) ∧
      next.vars 256 = some .erased ∧
      (∀ v, v < 220 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  have pid := SourcePubkeyEq.result_of_equal s _ _ program
  have a := SourcePubkeyEq.result_of_equal s _ _ equalA
  have b := SourcePubkeyEq.result_of_equal s _ _ equalB
  have c := SourcePubkeyEq.result_of_equal s _ _ equalC
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h219,h183,h206,h211,h106,h132,h133,h137,h26,h28,h19] <;> rfl)) ?_
        | (refine .step (.letCall (by
              simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
                h219,h211,h106,h132,h133,h137] <;> rfl)) ?_
           refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
            ← svmState_readU8_eq_loadBytes,SvmState.readU8,pid,a,b,c,boolW,beq_iff_eq,
            show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,

            byte_and_one,UInt8.toUInt64_inj,flagA,flagB,flagC,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 220 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 220 ∧ v ≠ 221 ∧ v ≠ 222 ∧ v ≠ 223 ∧ v ≠ 224 ∧ v ≠ 225 ∧ v ≠ 226 ∧ v ≠ 227 ∧ v ≠ 228 ∧ v ≠ 229 ∧ v ≠ 230 ∧ v ≠ 231 ∧ v ≠ 232 ∧ v ≠ 233 ∧ v ≠ 234 ∧ v ≠ 235 ∧ v ≠ 236 ∧ v ≠ 237 ∧ v ≠ 238 ∧ v ≠ 239 ∧ v ≠ 240 ∧ v ≠ 241 ∧ v ≠ 242 ∧ v ≠ 243 ∧ v ≠ 244 ∧ v ≠ 245 ∧ v ≠ 246 ∧ v ≠ 247 ∧ v ≠ 248 ∧ v ≠ 249 ∧ v ≠ 250 ∧ v ≠ 251 ∧ v ≠ 252 ∧ v ≠ 253 ∧ v ≠ 254 ∧ v ≠ 255 ∧ v ≠ 256 :=
        ⟨neq 220 (by decide), neq 221 (by decide), neq 222 (by decide), neq 223 (by decide), neq 224 (by decide), neq 225 (by decide), neq 226 (by decide), neq 227 (by decide), neq 228 (by decide), neq 229 (by decide), neq 230 (by decide), neq 231 (by decide), neq 232 (by decide), neq 233 (by decide), neq 234 (by decide), neq 235 (by decide), neq 236 (by decide), neq 237 (by decide), neq 238 (by decide), neq 239 (by decide), neq 240 (by decide), neq 241 (by decide), neq 242 (by decide), neq 243 (by decide), neq 244 (by decide), neq 245 (by decide), neq 246 (by decide), neq 247 (by decide), neq 248 (by decide), neq 249 (by decide), neq 250 (by decide), neq 251 (by decide), neq 252 (by decide), neq 253 (by decide), neq 254 (by decide), neq 255 (by decide), neq 256 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceInstructionsMetas
