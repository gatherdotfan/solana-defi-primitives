import VaultV1.Proofs.SourceCreationAccountModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAccounts

theorem accepts (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) = 0)
    (recipientExec : s.mem (recipient + 3) = 0)
    (vaultOwner : readPubkey s (vault + 40) = readPubkey s (system + 8))
    (vaultLen : s.readU64 (vault + 80) = 0)
    (vaultExec : s.mem (vault + 3) = 0) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1019 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_959 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 257 = some (.scalar (system + 8)) ∧
      next.vars 261 = some (.scalar (system + 8 + 8)) ∧
      next.vars 265 = some (.scalar (system + 8 + 16)) ∧
      next.vars 269 = some (.scalar (system + 8 + 24)) ∧
      next.vars 273 = some (.scalar (0)) ∧
      next.vars 278 = some (.scalar (3)) ∧
      next.vars 284 = some (.scalar (40)) ∧
      next.vars 285 = some (.scalar (recipient + 40)) ∧
      next.vars 302 = some (.scalar (recipient + 80)) ∧
      next.vars 307 = some (.scalar (recipient + 3)) ∧
      next.vars 312 = some (.scalar (vault + 40)) ∧
      next.vars 316 = some (.scalar (vault + 80)) ∧
      next.vars 321 = some (.scalar (vault + 3)) ∧
      next.vars 324 = some .erased ∧
      next.vars 289 = some (.scalar Err.illegalOwner) ∧
      (∀ v, v < 257 → next.vars v = env.vars v) ∧
      (∃ captured : MonoEnv,
        next.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
          ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps ∧
        captured.jps = env.jps ∧
        ∀ v, v < 290 → captured.vars v = next.vars v) := by
  have recipientEq := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  have vaultEq := SourcePubkeyEq.result_of_equal s _ _ vaultOwner
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
              h54,h11,h161,h168,h28,h39,h175,h12,h256] <;> rfl)) ?_
        | (refine .step (.letCall (by
              simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
                ] <;> rfl)) ?_
           refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
            ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
            recipientEq,vaultEq,boolW,beq_iff_eq,
            show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
            UInt8.toUInt64_inj,systemKey,systemExec,recipientLen,recipientExec,vaultLen,vaultExec,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp]
      have neq (n : Nat) (bound : 257 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 257 ∧ v ≠ 258 ∧ v ≠ 259 ∧ v ≠ 260 ∧ v ≠ 261 ∧ v ≠ 262 ∧ v ≠ 263 ∧ v ≠ 264 ∧ v ≠ 265 ∧ v ≠ 266 ∧ v ≠ 267 ∧ v ≠ 268 ∧ v ≠ 269 ∧ v ≠ 270 ∧ v ≠ 271 ∧ v ≠ 272 ∧ v ≠ 273 ∧ v ≠ 274 ∧ v ≠ 275 ∧ v ≠ 276 ∧ v ≠ 277 ∧ v ≠ 278 ∧ v ≠ 279 ∧ v ≠ 280 ∧ v ≠ 281 ∧ v ≠ 282 ∧ v ≠ 283 ∧ v ≠ 284 ∧ v ≠ 285 ∧ v ≠ 286 ∧ v ≠ 287 ∧ v ≠ 288 ∧ v ≠ 289 ∧ v ≠ 290 ∧ v ≠ 291 ∧ v ≠ 292 ∧ v ≠ 293 ∧ v ≠ 294 ∧ v ≠ 295 ∧ v ≠ 296 ∧ v ≠ 297 ∧ v ≠ 298 ∧ v ≠ 299 ∧ v ≠ 300 ∧ v ≠ 301 ∧ v ≠ 302 ∧ v ≠ 303 ∧ v ≠ 304 ∧ v ≠ 305 ∧ v ≠ 306 ∧ v ≠ 307 ∧ v ≠ 308 ∧ v ≠ 309 ∧ v ≠ 310 ∧ v ≠ 311 ∧ v ≠ 312 ∧ v ≠ 313 ∧ v ≠ 314 ∧ v ≠ 315 ∧ v ≠ 316 ∧ v ≠ 317 ∧ v ≠ 318 ∧ v ≠ 319 ∧ v ≠ 320 ∧ v ≠ 321 ∧ v ≠ 322 ∧ v ≠ 323 ∧ v ≠ 324 ∧ v ≠ 325 :=
        ⟨neq 257 (by decide), neq 258 (by decide), neq 259 (by decide), neq 260 (by decide), neq 261 (by decide), neq 262 (by decide), neq 263 (by decide), neq 264 (by decide), neq 265 (by decide), neq 266 (by decide), neq 267 (by decide), neq 268 (by decide), neq 269 (by decide), neq 270 (by decide), neq 271 (by decide), neq 272 (by decide), neq 273 (by decide), neq 274 (by decide), neq 275 (by decide), neq 276 (by decide), neq 277 (by decide), neq 278 (by decide), neq 279 (by decide), neq 280 (by decide), neq 281 (by decide), neq 282 (by decide), neq 283 (by decide), neq 284 (by decide), neq 285 (by decide), neq 286 (by decide), neq 287 (by decide), neq 288 (by decide), neq 289 (by decide), neq 290 (by decide), neq 291 (by decide), neq 292 (by decide), neq 293 (by decide), neq 294 (by decide), neq 295 (by decide), neq 296 (by decide), neq 297 (by decide), neq 298 (by decide), neq 299 (by decide), neq 300 (by decide), neq 301 (by decide), neq 302 (by decide), neq 303 (by decide), neq 304 (by decide), neq 305 (by decide), neq 306 (by decide), neq 307 (by decide), neq 308 (by decide), neq 309 (by decide), neq 310 (by decide), neq 311 (by decide), neq 312 (by decide), neq 313 (by decide), neq 314 (by decide), neq 315 (by decide), neq 316 (by decide), neq 317 (by decide), neq 318 (by decide), neq 319 (by decide), neq 320 (by decide), neq 321 (by decide), neq 322 (by decide), neq 323 (by decide), neq 324 (by decide), neq 325 (by decide)⟩
      simp_all only [↓reduceIte]
    · refine ⟨⟨_,_⟩,rfl,rfl,?_⟩
      intro v small
      simp only [SourceReserve.lookup_bind,SourceReserve.lookup_jp]
      have neq (n : Nat) (bound : 290 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 302 (by decide), neq 303 (by decide), neq 304 (by decide), neq 305 (by decide), neq 306 (by decide), neq 307 (by decide), neq 308 (by decide), neq 309 (by decide), neq 310 (by decide), neq 311 (by decide), neq 312 (by decide), neq 313 (by decide), neq 314 (by decide), neq 315 (by decide), neq 316 (by decide), neq 317 (by decide), neq 318 (by decide), neq 319 (by decide), neq 320 (by decide), neq 321 (by decide), neq 322 (by decide), neq 323 (by decide), neq 324 (by decide), neq 325 (by decide), ↓reduceIte]


end VaultV1.Proofs.SourceCreationAccounts
