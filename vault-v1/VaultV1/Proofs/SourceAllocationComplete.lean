import VaultV1.Proofs.SourceAssignmentComplete
import VaultV1.Proofs.SourceInitializationModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAllocationComplete

structure Ready (env : MonoEnv) (buf system vault recipient keyA keyB keyC programId : Ptr) : Prop where
  h515 : env.vars 515 = some .erased
  h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system))
  h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8))
  h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16))
  h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24))
  h273 : env.vars 273 = some (.scalar 0)
  h477 : env.vars 477 = some (.scalar buf)
  h478 : env.vars 478 = some (.scalar (buf + 8))
  h11 : env.vars 11 = some (.scalar 8)
  h278 : env.vars 278 = some (.scalar 3)
  h180 : env.vars 180 = some (.scalar 4)
  h284 : env.vars 284 = some (.scalar 40)
  h504 : env.vars 504 = some (.scalar (AccountView.keyPtr vault))
  h26 : env.vars 26 = some (.scalar 1)
  h377 : env.vars 377 = some (.scalar 56)
  h12 : env.vars 12 = some (.scalar vault)
  h161 : env.vars 161 = some (.scalar 16)
  h168 : env.vars 168 = some (.scalar 24)
  h336 : env.vars 336 = some (.scalar 32)
  h19 : env.vars 19 = some (.scalar 1)
  h106 : env.vars 106 = some (.scalar programId)
  h289 : env.vars 289 = some (.scalar Err.illegalOwner)
  h175 : env.vars 175 = some (.scalar 80)
  h72 : env.vars 72 = some (.scalar Err.invalidAccountData)
  h182 : env.vars 182 = some (.scalar 88)
  h132 : env.vars 132 = some (.scalar (AccountView.keyPtr keyA))
  h133 : env.vars 133 = some (.scalar (AccountView.keyPtr keyB))
  h291 : env.vars 291 = some (.scalar 72)
  h137 : env.vars 137 = some (.scalar (AccountView.keyPtr keyC))
  h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient))
  h480 : env.vars 480 = some (.scalar (buf + 88))

/-- Complete actual Allocate/Assign/initialization suffix, with genuine host
aborts preserved. Runtime outcomes are case-split, never assumed successful. -/
theorem all_outcomes (s : SvmState) (buf sp system vault recipient keyA keyB keyC programId : Ptr)
    (env : MonoEnv) (ready : Ready env buf system vault recipient keyA keyB keyC programId) :
    SourceCreationOutcome.Relates (SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId)
      s ArtifactFrontier.code_550 env sp := by
  by_cases systemKey : Create.SystemKey s system
  · obtain ⟨checked, checks, unit, old, _⟩ :=
      SourceAllocationSystem.accepts s sp system env [] ready.h257 ready.h261 ready.h265 ready.h269
        ready.h515 ready.h273 systemKey
    obtain ⟨wired, wire, h533,h535,h537,h541,h549,h550,h554,h558,h563,h567,h574,h578,h582,h587,frame,_⟩ :=
      SourceAllocationWire.prepares s buf sp system vault checked []
        ((old 477 (by decide)).trans ready.h477)
        ((old 478 (by decide)).trans ready.h478)
        ((old 11 (by decide)).trans ready.h11)
        unit
        ((old 278 (by decide)).trans ready.h278)
        ((old 180 (by decide)).trans ready.h180)
        ((old 284 (by decide)).trans ready.h284)
        ((old 504 (by decide)).trans ready.h504)
        ((old 26 (by decide)).trans ready.h26)
        ((old 377 (by decide)).trans ready.h377)
        ((old 12 (by decide)).trans ready.h12)
        ((old 257 (by decide)).trans ready.h257)
        ((old 161 (by decide)).trans ready.h161)
        ((old 168 (by decide)).trans ready.h168)
        ((old 336 (by decide)).trans ready.h336)
        ((old 19 (by decide)).trans ready.h19)
    have older (v : MonoVar) (small : v < 516) : wired.vars v = env.vars v :=
      (frame v (Nat.lt_trans small (by decide))).trans (old v small)
    have prepared := SourceHelpers.steps_trans checks wire
    have one := (older 19 (by decide)).trans ready.h19
    cases call : sysInvokeSignedC (buf + 96) (buf + 96 + 56) 1 (buf + 96 + 152) 1
      (Create.allocationState s system vault (buf + 8) (buf + 96)) with
    | err error t =>
      refine Or.inr ⟨error,t,?_,?_⟩
      · simp only [SourceInitializationModel.afterSigned, Bind.bind, SolanaM.bind,
          SourceAllocationCall.source_run s _ _ _ _ systemKey,call]
      · exact SourceHelpers.steps_trans prepared
          (SourceAllocationCall.abort _ t (buf + 96) sp error wired [] h533 h567 one h537 call)
    | ok rc t =>
      have called := SourceAllocationCall.normal _ t (buf + 96) sp rc wired [] h533 h567 one h537 call
      by_cases zero : rc = 0
      · subst rc
        obtain ⟨passed,passedTrace,unit,unchanged,_⟩ :=
          SourceAllocationCall.accepts t sp (wired.bind 591 (.scalar 0)) [] rfl
            (by simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using
              (older 273 (by decide)).trans ready.h273)
        have original (v : MonoVar) (small : v < 516) : passed.vars v = env.vars v := by
          rw [unchanged v (Nat.lt_trans small (by decide))]
          simpa only [SourceReserve.lookup_bind, ite_eq_right (Nat.ne_of_lt
            (Nat.lt_trans small (by decide : 516 < 591)))] using older v small
        have assigned : SourceAssignmentComplete.Ready passed (buf + 96) (buf + 8) (buf + 88)
            system vault recipient keyA keyB keyC programId := by
          constructor
          · exact unit
          · exact (original 257 (by decide)).trans ready.h257
          · exact (original 261 (by decide)).trans ready.h261
          · exact (original 265 (by decide)).trans ready.h265
          · exact (original 269 (by decide)).trans ready.h269
          · exact (original 273 (by decide)).trans ready.h273
          · rw [unchanged 537 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h537
          · exact (original 478 (by decide)).trans ready.h478
          · rw [unchanged 541 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h541
          · exact (original 278 (by decide)).trans ready.h278
          · rw [unchanged 535 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h535
          · rw [unchanged 550 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h550
          · exact (original 106 (by decide)).trans ready.h106
          · rw [unchanged 554 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h554
          · exact (original 504 (by decide)).trans ready.h504
          · rw [unchanged 558 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h558
          · exact (original 26 (by decide)).trans ready.h26
          · rw [unchanged 563 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h563
          · rw [unchanged 567 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h567
          · exact (original 12 (by decide)).trans ready.h12
          · rw [unchanged 533 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h533
          · rw [unchanged 574 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h574
          · rw [unchanged 578 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h578
          · exact (original 19 (by decide)).trans ready.h19
          · rw [unchanged 582 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h582
          · rw [unchanged 587 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h587
          · exact (original 284 (by decide)).trans ready.h284
          · exact (original 289 (by decide)).trans ready.h289
          · exact (original 175 (by decide)).trans ready.h175
          · rw [unchanged 549 (by decide)]
            simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using h549
          · exact (original 72 (by decide)).trans ready.h72
          · exact (original 182 (by decide)).trans ready.h182
          · exact (original 11 (by decide)).trans ready.h11
          · exact (original 132 (by decide)).trans ready.h132
          · exact (original 133 (by decide)).trans ready.h133
          · exact (original 291 (by decide)).trans ready.h291
          · exact (original 137 (by decide)).trans ready.h137
          · exact (original 472 (by decide)).trans ready.h472
          · exact (original 480 (by decide)).trans ready.h480
        have source : SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId s =
            SourceAssignmentComplete.action system vault recipient keyA keyB keyC programId (buf + 8) (buf + 96) (buf + 88) t := by
          simp only [SourceInitializationModel.afterSigned, SourceAllocationCall.source_run s _ _ _ _ systemKey,
            call, SolanaM.require, beq_self_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure,
            SourceAssignmentComplete.action]
        exact SourceCreationOutcome.prepend _ _ s t _ _ env passed sp source
          (SourceHelpers.steps_trans prepared (SourceHelpers.steps_trans called passedTrace))
          (SourceAssignmentComplete.all_outcomes t (buf + 96) (buf + 8) (buf + 88) sp system vault recipient
            keyA keyB keyC programId passed assigned)
      · refine Or.inl ?_
        have source : SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId s =
            .err rc t := by
          simp only [SourceInitializationModel.afterSigned, SourceAllocationCall.source_run s _ _ _ _ systemKey,
            call, SolanaM.require, beq_iff_eq, zero, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.fail]
        have result : SolanaM.runEntry (SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId) s =
            (rc,t) := by simp [SolanaM.runEntry,source,zero]
        change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
        rw [result]
        exact SourceHelpers.steps_trans prepared (SourceHelpers.steps_trans called
          (SourceAllocationCall.rejects t sp rc (wired.bind 591 (.scalar rc)) rfl
            (by simpa only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] using
              (older 273 (by decide)).trans ready.h273) zero))
  · refine Or.inl ?_
    have source : SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId s =
        .err Err.incorrectProgramId s := by
      simp only [SourceInitializationModel.afterSigned, Bind.bind, SolanaM.bind,
        SourceAllocationSystem.source_rejects s _ _ _ _ systemKey]
    have result : SolanaM.runEntry (SourceInitializationModel.afterSigned buf vault recipient keyA keyB keyC system programId) s =
        (Err.incorrectProgramId,s) := by
      simp only [SolanaM.runEntry, source]
      rfl
    change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
    rw [result]
    exact SourceAllocationSystem.rejects s sp system env ready.h257 ready.h261 ready.h265 ready.h269
      ready.h515 ready.h273 systemKey

end VaultV1.Proofs.SourceAllocationComplete
