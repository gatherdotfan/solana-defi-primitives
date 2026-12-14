import VaultV1.Proofs.SourceInitializationSeeds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationPda

/-- The actual PDA syscall's normal result reaches the real post-call block. -/
theorem normal (s t : SvmState) (buf sp programId rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 478 = some (.scalar (buf + 8)))
    (count : env.vars 103 = some (.scalar 2))
    (program : env.vars 106 = some (.scalar programId))
    (address : env.vars 479 = some (.scalar (buf + 56)))
    (bump : env.vars 480 = some (.scalar (buf + 88)))
    (run : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88) s = .ok rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_568 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_567 (env.bind 500 (.scalar rc)) kont ⟨t.mem,t.toMeta,sp⟩) :=
  .step (.letVal (SourceHostCalls.pda_ok _ _ env 478 103 106 479 480
    (buf + 8) 2 programId (buf + 56) (buf + 88) s t sp rc
    seeds count program address bump run)) (.refl _)

/-- A real PDA abort traps the extracted execution before its normal-result wrapper. -/
theorem abort (s t : SvmState) (buf sp programId code : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 478 = some (.scalar (buf + 8)))
    (count : env.vars 103 = some (.scalar 2))
    (program : env.vars 106 = some (.scalar programId))
    (address : env.vars 479 = some (.scalar (buf + 56)))
    (bump : env.vars 480 = some (.scalar (buf + 88)))
    (run : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88) s = .err code t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_568 env kont ⟨s.mem,s.toMeta,sp⟩) .trapped :=
  .step (.letTrap (SourceHostCalls.pda_abort _ _ env 478 103 106 479 480
    (buf + 8) 2 programId (buf + 56) (buf + 88) s t sp code
    seeds count program address bump run)) (.refl _)

/-- The real initializer propagates the same abort before canonical comparison,
allocation, assignment, or permanent initialization writes. -/
theorem source_abort (s t : SvmState) (buf vault recipient keyA keyB keyC system programId code : Ptr)
    (run : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
      (Create.seedState buf s recipient) = .err code t) :
    initializeVaultAt buf vault recipient keyA keyB keyC system programId s = .err code t := by
  have call := run
  unfold Create.seedState at call
  simp only [initializeVaultAt, storeU64, rawStoreU64, Bind.bind, SolanaM.bind,
    tryFindProgramAddress]
  rw [call]

/-- Construct the real seed memory and execute a normal PDA result, retaining all
older live values needed by the remaining initializer. -/
theorem prepared_normal (s t : SvmState) (buf sp programId rc : Ptr) (recipient : AccountView)
    (env : MonoEnv) (kont : MonoKont)
    (h477 : env.vars 477 = some (.scalar buf)) (h11 : env.vars 11 = some (.scalar 8))
    (h377 : env.vars 377 = some (.scalar 56)) (h182 : env.vars 182 = some (.scalar 88))
    (h475 : env.vars 475 = some .erased)
    (h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient)))
    (h161 : env.vars 161 = some (.scalar 16)) (h168 : env.vars 168 = some (.scalar 24))
    (h336 : env.vars 336 = some (.scalar 32))
    (h103 : env.vars 103 = some (.scalar 2))
    (h106 : env.vars 106 = some (.scalar programId))
    (run : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
      (Create.seedState buf s recipient) = .ok rc t) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_585 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_567 next kont ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 500 = some (.scalar rc) ∧
      next.vars 478 = some (.scalar (buf + 8)) ∧
      next.vars 479 = some (.scalar (buf + 56)) ∧
      next.vars 480 = some (.scalar (buf + 88)) ∧
      (∀ v, v < 478 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  obtain ⟨ready, prepared, seeds, address, bump, frame, joins⟩ :=
    SourceInitializationSeeds.prepares s buf sp recipient env kont
      h477 h11 h377 h182 h475 h472 h161 h168 h336
  have count : ready.vars 103 = some (.scalar 2) := (frame 103 (by decide)).trans h103
  have program : ready.vars 106 = some (.scalar programId) := (frame 106 (by decide)).trans h106
  refine ⟨ready.bind 500 (.scalar rc), SourceHelpers.steps_trans prepared
    (normal (Create.seedState buf s recipient) t buf sp programId rc ready kont
      seeds count program address bump run), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [SourceReserve.lookup_bind, show (478 : MonoVar) ≠ 500 by decide, ↓reduceIte] using seeds
  · simpa only [SourceReserve.lookup_bind, show (479 : MonoVar) ≠ 500 by decide, ↓reduceIte] using address
  · simpa only [SourceReserve.lookup_bind, show (480 : MonoVar) ≠ 500 by decide, ↓reduceIte] using bump
  · intro v small
    have different : v ≠ 500 := by
      intro eq
      exact (Nat.not_lt_of_ge (by decide : 478 ≤ 500)) (eq ▸ small)
    simpa only [SourceReserve.lookup_bind, different, ↓reduceIte] using frame v small
  · intro j
    simpa only [SourceReserve.findJp_bind] using joins j

/-- The complete seed prefix reaches the genuine runtime abort, with no normal
nonzero-return substitution and no successful-validation assumption. -/
theorem prepared_abort (s t : SvmState) (buf sp programId rc : Ptr) (recipient : AccountView)
    (env : MonoEnv) (kont : MonoKont)
    (h477 : env.vars 477 = some (.scalar buf)) (h11 : env.vars 11 = some (.scalar 8))
    (h377 : env.vars 377 = some (.scalar 56)) (h182 : env.vars 182 = some (.scalar 88))
    (h475 : env.vars 475 = some .erased)
    (h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient)))
    (h161 : env.vars 161 = some (.scalar 16)) (h168 : env.vars 168 = some (.scalar 24))
    (h336 : env.vars 336 = some (.scalar 32))
    (h103 : env.vars 103 = some (.scalar 2))
    (h106 : env.vars 106 = some (.scalar programId))
    (run : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
      (Create.seedState buf s recipient) = .err rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_585 env kont ⟨s.mem,s.toMeta,sp⟩) .trapped := by
  obtain ⟨ready, prepared, seeds, address, bump, frame, _⟩ :=
    SourceInitializationSeeds.prepares s buf sp recipient env kont
      h477 h11 h377 h182 h475 h472 h161 h168 h336
  exact SourceHelpers.steps_trans prepared
    (abort (Create.seedState buf s recipient) t buf sp programId rc ready kont
      seeds ((frame 103 (by decide)).trans h103) ((frame 106 (by decide)).trans h106)
      address bump run)

end VaultV1.Proofs.SourceInitializationPda
