import VaultV1.Proofs.SourceSquadsPda
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsCustody

/-- The actual second Squads seed marshalling has exactly its six source stores. -/
theorem prepares (s : SvmState) (buf sp multisig : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h414 : env.vars 414 = some (.scalar (buf + 56 + 16)))
    (h436 : env.vars 436 = some (.scalar (multisig + 8)))
    (h418 : env.vars 418 = some (.scalar (buf + 56 + 24)))
    (h336 : env.vars 336 = some (.scalar (32)))
    (h423 : env.vars 423 = some (.scalar (buf + 56 + 32)))
    (h372 : env.vars 372 = some (.scalar (buf + 40)))
    (h427 : env.vars 427 = some (.scalar (buf + 56 + 40)))
    (h302 : env.vars 302 = some (.scalar (5)))
    (h378 : env.vars 378 = some (.scalar (buf + 56)))
    (h373 : env.vars 373 = some (.scalar (48)))
    (h374 : env.vars 374 = some (.scalar (buf + 48)))
    (h377 : env.vars 377 = some (.scalar (56)))
    (h19 : env.vars 19 = some (.scalar (1)))
    (h446 : env.vars 446 = some .erased) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_613 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_599 next kont
          ⟨(SquadsAddresses.custodyPrepared s buf multisig).mem,
           (SquadsAddresses.custodyPrepared s buf multisig).toMeta,sp⟩) ∧
      next.vars 460 = some (.scalar (buf + 56 + 48)) ∧
      next.vars 464 = some (.scalar (buf + 56 + 56)) ∧
      next.vars 467 = some .erased ∧
      (∀ v, v < 448 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h414,h436,h418,h336,h423,h372,h427,h302,h378,h373,h374,h377,h19,h446] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      simp only [SquadsAddresses.custodyPrepared,SourceMemory.writeU64_state,
        AccountView.keyPtr,ABI.accKeyOffset,UInt64.add_assoc,UInt64.reduceAdd,
        SourceHelpers.word_mask]
      exact .refl _
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl
    · simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 448 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 448 (by decide), neq 449 (by decide), neq 450 (by decide), neq 451 (by decide), neq 452 (by decide), neq 453 (by decide), neq 454 (by decide), neq 455 (by decide), neq 456 (by decide), neq 457 (by decide), neq 458 (by decide), neq 459 (by decide), neq 460 (by decide), neq 461 (by decide), neq 462 (by decide), neq 463 (by decide), neq 464 (by decide), neq 465 (by decide), neq 466 (by decide), neq 467 (by decide), ↓reduceIte]
    · rfl

end VaultV1.Proofs.SourceSquadsCustody
