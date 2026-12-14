import VaultV1.Proofs.SourceAllocationComplete
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationComplete

structure Ready (env : MonoEnv) (buf system vault recipient keyA keyB keyC programId : Ptr) : Prop where
  h475 : env.vars 475 = some .erased
  h477 : env.vars 477 = some (.scalar buf)
  h11 : env.vars 11 = some (.scalar 8)
  h377 : env.vars 377 = some (.scalar 56)
  h182 : env.vars 182 = some (.scalar 88)
  h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient))
  h161 : env.vars 161 = some (.scalar 16)
  h168 : env.vars 168 = some (.scalar 24)
  h336 : env.vars 336 = some (.scalar 32)
  h103 : env.vars 103 = some (.scalar 2)
  h106 : env.vars 106 = some (.scalar programId)
  h273 : env.vars 273 = some (.scalar 0)
  h12 : env.vars 12 = some (.scalar vault)
  h284 : env.vars 284 = some (.scalar 40)
  h19 : env.vars 19 = some (.scalar 1)
  h435 : env.vars 435 = some (.scalar Err.invalidSeeds)
  h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system))
  h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8))
  h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16))
  h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24))
  h278 : env.vars 278 = some (.scalar 3)
  h180 : env.vars 180 = some (.scalar 4)
  h26 : env.vars 26 = some (.scalar 1)
  h289 : env.vars 289 = some (.scalar Err.illegalOwner)
  h175 : env.vars 175 = some (.scalar 80)
  h72 : env.vars 72 = some (.scalar Err.invalidAccountData)
  h132 : env.vars 132 = some (.scalar (AccountView.keyPtr keyA))
  h133 : env.vars 133 = some (.scalar (AccountView.keyPtr keyB))
  h291 : env.vars 291 = some (.scalar 72)
  h137 : env.vars 137 = some (.scalar (AccountView.keyPtr keyC))

/-- Complete actual initializer source correspondence, from seed construction
through PDA guards, both native CPIs and permanent writes. No accepted-key,
successful-call, final-state, or halting premise is supplied. Host aborts are
preserved explicitly rather than converted to normal nonzero return values. -/
theorem all_outcomes (s : SvmState) (buf sp system vault recipient keyA keyB keyC programId : Ptr)
    (env : MonoEnv) (ready : Ready env buf system vault recipient keyA keyB keyC programId) :
    SourceCreationOutcome.Relates (initializeVaultAt buf vault recipient keyA keyB keyC system programId)
      s ArtifactFrontier.code_585 env sp := by
  cases call : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
    (Create.seedState buf s recipient) with
  | err error t =>
    refine Or.inr ⟨error,t,SourceInitializationPda.source_abort s t buf vault recipient keyA keyB keyC system programId error call,?_⟩
    exact SourceInitializationPda.prepared_abort s t buf sp programId error recipient env []
      ready.h477 ready.h11 ready.h377 ready.h182 ready.h475 ready.h472 ready.h161 ready.h168
      ready.h336 ready.h103 ready.h106 call
  | ok rc t =>
    obtain ⟨found,findTrace,returned,seeds,address,bump,old,_⟩ :=
      SourceInitializationPda.prepared_normal s t buf sp programId rc recipient env []
        ready.h477 ready.h11 ready.h377 ready.h182 ready.h475 ready.h472 ready.h161 ready.h168
        ready.h336 ready.h103 ready.h106 call
    by_cases zero : rc = 0
    · subst rc
      by_cases canonical : readPubkey t (AccountView.keyPtr vault) = readPubkey t (buf + 56)
      · obtain ⟨signed,signTrace,key,unit,unchanged,_⟩ :=
          SourceInitializationGuards.prepares_allocation t buf sp vault found [] returned
            ((old 273 (by decide)).trans ready.h273)
            ((old 12 (by decide)).trans ready.h12)
            ((old 11 (by decide)).trans ready.h11) address seeds bump
            ((old 336 (by decide)).trans ready.h336)
            ((old 284 (by decide)).trans ready.h284)
            ((old 19 (by decide)).trans ready.h19) canonical
        have original (v : MonoVar) (small : v < 478) : signed.vars v = env.vars v :=
          (unchanged v (Nat.lt_trans small (by decide))).trans (old v small)
        have allocation : SourceAllocationComplete.Ready signed buf system vault recipient keyA keyB keyC programId := by
          constructor
          · exact unit
          · exact (original 257 (by decide)).trans ready.h257
          · exact (original 261 (by decide)).trans ready.h261
          · exact (original 265 (by decide)).trans ready.h265
          · exact (original 269 (by decide)).trans ready.h269
          · exact (original 273 (by decide)).trans ready.h273
          · exact (original 477 (by decide)).trans ready.h477
          · exact (unchanged 478 (by decide)).trans seeds
          · exact (original 11 (by decide)).trans ready.h11
          · exact (original 278 (by decide)).trans ready.h278
          · exact (original 180 (by decide)).trans ready.h180
          · exact (original 284 (by decide)).trans ready.h284
          · exact key
          · exact (original 26 (by decide)).trans ready.h26
          · exact (original 377 (by decide)).trans ready.h377
          · exact (original 12 (by decide)).trans ready.h12
          · exact (original 161 (by decide)).trans ready.h161
          · exact (original 168 (by decide)).trans ready.h168
          · exact (original 336 (by decide)).trans ready.h336
          · exact (original 19 (by decide)).trans ready.h19
          · exact (original 106 (by decide)).trans ready.h106
          · exact (original 289 (by decide)).trans ready.h289
          · exact (original 175 (by decide)).trans ready.h175
          · exact (original 72 (by decide)).trans ready.h72
          · exact (original 182 (by decide)).trans ready.h182
          · exact (original 132 (by decide)).trans ready.h132
          · exact (original 133 (by decide)).trans ready.h133
          · exact (original 291 (by decide)).trans ready.h291
          · exact (original 137 (by decide)).trans ready.h137
          · exact (original 472 (by decide)).trans ready.h472
          · exact (unchanged 480 (by decide)).trans bump
        have source : initializeVaultAt buf vault recipient keyA keyB keyC system programId s =
            SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId
              (Create.signedSeedState t buf) := by
          rw [SourceInitializationModel.run_eq, call]
          simp only [↓reduceIte,canonical]
        exact SourceCreationOutcome.prepend _ _ s (Create.signedSeedState t buf) _ _ env signed sp source
          (SourceHelpers.steps_trans findTrace signTrace)
          (SourceAllocationComplete.all_outcomes (Create.signedSeedState t buf) buf sp system vault recipient
            keyA keyB keyC programId signed allocation)
      · refine Or.inl ?_
        have source : initializeVaultAt buf vault recipient keyA keyB keyC system programId s =
            .err Err.invalidSeeds t := by
          rw [SourceInitializationModel.run_eq, call]
          simp only [↓reduceIte,canonical]
        have result : SolanaM.runEntry (initializeVaultAt buf vault recipient keyA keyB keyC system programId) s =
            (Err.invalidSeeds,t) := by
          simp only [SolanaM.runEntry,source]
          rfl
        change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
        rw [result]
        exact SourceHelpers.steps_trans findTrace
          (SourceInitializationGuards.rejects_key t buf sp vault found returned
            ((old 273 (by decide)).trans ready.h273)
            ((old 12 (by decide)).trans ready.h12)
            ((old 11 (by decide)).trans ready.h11) address
            ((old 435 (by decide)).trans ready.h435) canonical)
    · refine Or.inl ?_
      have source : initializeVaultAt buf vault recipient keyA keyB keyC system programId s =
          .err Err.invalidSeeds t := by
        rw [SourceInitializationModel.run_eq,call]
        simp only [zero,↓reduceIte]
      have result : SolanaM.runEntry (initializeVaultAt buf vault recipient keyA keyB keyC system programId) s =
          (Err.invalidSeeds,t) := by
        simp only [SolanaM.runEntry,source]
        rfl
      change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
      rw [result]
      exact SourceHelpers.steps_trans findTrace
        (SourceInitializationGuards.rejects_result t sp rc found returned
          ((old 273 (by decide)).trans ready.h273)
          ((old 435 (by decide)).trans ready.h435) zero)

end VaultV1.Proofs.SourceInitializationComplete
