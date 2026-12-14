import VaultV1.Proofs.SourceInitializationSeeds
import VaultV1.Proofs.SquadsAddressPreparation
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsPreparation

/-- Actual extracted first Squads PDA marshalling, including aliasing and
machine-word wraparound, with no native-call success premise. -/
theorem prepares (s : SvmState) (buf sp multisig : Ptr) (index : UInt8)
    (env : MonoEnv) (kont : MonoKont)
    (h294 : env.vars 294 = some (.scalar (buf)))
    (h336 : env.vars 336 = some (.scalar (32)))
    (h284 : env.vars 284 = some (.scalar (40)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h161 : env.vars 161 = some (.scalar (16)))
    (h168 : env.vars 168 = some (.scalar (24)))
    (h292 : env.vars 292 = some (.scalar (multisig + 88)))
    (h296 : env.vars 296 = some (.scalar (0x6823e247cec48106)))
    (h300 : env.vars 300 = some (.scalar (0x09af87c85e55b1b8)))
    (h293 : env.vars 293 = some (.scalar (0xf5a36cb6fb7efc2e)))
    (h298 : env.vars 298 = some (.scalar (0xa8b79cacd468bf2f)))
    (h299 : env.vars 299 = some (.scalar (index.toUInt64)))
    (h369 : env.vars 369 = some .erased) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_680 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_633 next kont
          ⟨(SquadsAddresses.prepared s buf multisig index).mem,
           (SquadsAddresses.prepared s buf multisig index).toMeta,sp⟩) ∧
      next.vars 371 = some (.scalar (buf + 32)) ∧
      next.vars 372 = some (.scalar (buf + 40)) ∧
      next.vars 373 = some (.scalar (48)) ∧
      next.vars 374 = some (.scalar (buf + 48)) ∧
      next.vars 375 = some (.scalar (49)) ∧
      next.vars 376 = some (.scalar (buf + 49)) ∧
      next.vars 377 = some (.scalar (56)) ∧
      next.vars 378 = some (.scalar (buf + 56)) ∧
      next.vars 379 = some (.scalar (120)) ∧
      next.vars 380 = some (.scalar (buf + 120)) ∧
      next.vars 384 = some (.scalar (buf + 8)) ∧
      next.vars 388 = some (.scalar (buf + 16)) ∧
      next.vars 392 = some (.scalar (buf + 24)) ∧
      next.vars 396 = some (.scalar (0x67697369746c756d)) ∧
      next.vars 400 = some (.scalar (0x000000746c756176)) ∧
      next.vars 410 = some (.scalar (buf + 56 + 8)) ∧
      next.vars 414 = some (.scalar (buf + 56 + 16)) ∧
      next.vars 418 = some (.scalar (buf + 56 + 24)) ∧
      next.vars 422 = some (.scalar (multisig + 88 + 8)) ∧
      next.vars 423 = some (.scalar (buf + 56 + 32)) ∧
      next.vars 427 = some (.scalar (buf + 56 + 40)) ∧
      next.vars 430 = some .erased ∧
      (∀ v, v < 371 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h294,h336,h284,h11,h161,h168,h292,h296,h300,h293,h298,h299,h369] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      simp only [SquadsAddresses.prepared,SourceMemory.writeU64_state,SourceInitializationTail.writeU8_state,
        AccountView.dataPtr,ABI.accDataOffset,UInt64.add_zero,UInt64.add_assoc,UInt64.reduceAdd,
        SourceHelpers.word_mask]
      exact .refl _
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 371 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 371 (by decide), neq 372 (by decide), neq 373 (by decide), neq 374 (by decide), neq 375 (by decide), neq 376 (by decide), neq 377 (by decide), neq 378 (by decide), neq 379 (by decide), neq 380 (by decide), neq 381 (by decide), neq 382 (by decide), neq 383 (by decide), neq 384 (by decide), neq 385 (by decide), neq 386 (by decide), neq 387 (by decide), neq 388 (by decide), neq 389 (by decide), neq 390 (by decide), neq 391 (by decide), neq 392 (by decide), neq 393 (by decide), neq 394 (by decide), neq 395 (by decide), neq 396 (by decide), neq 397 (by decide), neq 398 (by decide), neq 399 (by decide), neq 400 (by decide), neq 401 (by decide), neq 402 (by decide), neq 403 (by decide), neq 404 (by decide), neq 405 (by decide), neq 406 (by decide), neq 407 (by decide), neq 408 (by decide), neq 409 (by decide), neq 410 (by decide), neq 411 (by decide), neq 412 (by decide), neq 413 (by decide), neq 414 (by decide), neq 415 (by decide), neq 416 (by decide), neq 417 (by decide), neq 418 (by decide), neq 419 (by decide), neq 420 (by decide), neq 421 (by decide), neq 422 (by decide), neq 423 (by decide), neq 424 (by decide), neq 425 (by decide), neq 426 (by decide), neq 427 (by decide), neq 428 (by decide), neq 429 (by decide), neq 430 (by decide), ↓reduceIte]
    · rfl

end VaultV1.Proofs.SourceSquadsPreparation
