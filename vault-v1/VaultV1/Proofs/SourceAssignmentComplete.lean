import VaultV1.Proofs.SourceAssignmentCall
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationOutcome

/-- Actual source/extraction agreement allows a genuine host abort to remain a
trap. It never replaces aborts with invented normal return codes. -/
def Relates (action : SolanaM Unit) (s : SvmState) (code : MonoCode) (env : MonoEnv) (sp : Ptr) : Prop :=
  (let result := SolanaM.runEntry action s
   MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
     (.running code env [] ⟨s.mem,s.toMeta,sp⟩)
     (.halted ⟨result.1,result.2.mem,result.2.toMeta⟩)) ∨
  ∃ error t, action s = .err error t ∧
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running code env [] ⟨s.mem,s.toMeta,sp⟩) .trapped

/-- Sequential composition transports a proved real source equation and a
proved extracted prefix; it does not invent a successful intermediate state. -/
theorem prepend (action continuation : SolanaM Unit) (s t : SvmState)
    (code next : MonoCode) (env later : MonoEnv) (sp : Ptr)
    (source : action s = continuation t)
    (trace : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running code env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running next later [] ⟨t.mem,t.toMeta,sp⟩))
    (tail : Relates continuation t next later sp) : Relates action s code env sp := by
  rcases tail with normal | ⟨error,u,failed,abort⟩
  · apply Or.inl
    have result : SolanaM.runEntry action s = SolanaM.runEntry continuation t := by
      unfold SolanaM.runEntry
      rw [source]
    change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
    rw [result]
    exact SourceHelpers.steps_trans trace normal
  · exact Or.inr ⟨error,u,source.trans failed,SourceHelpers.steps_trans trace abort⟩

end VaultV1.Proofs.SourceCreationOutcome
namespace VaultV1.Proofs.SourceAssignmentComplete

def action (system vault recipient keyA keyB keyC programId seeds buffer bump : Ptr) : SolanaM Unit := do
  let rc ← SourceInitializationTail.assignRaw system vault programId seeds buffer
  SourceInitializationTail.finish vault recipient keyA keyB keyC programId bump rc

structure Ready (env : MonoEnv) (buffer seeds bump system vault recipient keyA keyB keyC programId : Ptr) : Prop where
  h593 : env.vars 593 = some .erased
  h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system))
  h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8))
  h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16))
  h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24))
  h273 : env.vars 273 = some (.scalar 0)
  h537 : env.vars 537 = some (.scalar (buffer + 152))
  h478 : env.vars 478 = some (.scalar seeds)
  h541 : env.vars 541 = some (.scalar (buffer + 152 + 8))
  h278 : env.vars 278 = some (.scalar 3)
  h535 : env.vars 535 = some (.scalar (buffer + 112))
  h550 : env.vars 550 = some (.scalar (buffer + 112 + 4))
  h106 : env.vars 106 = some (.scalar programId)
  h554 : env.vars 554 = some (.scalar (buffer + 40))
  h504 : env.vars 504 = some (.scalar (AccountView.keyPtr vault))
  h558 : env.vars 558 = some (.scalar (buffer + 40 + 8))
  h26 : env.vars 26 = some (.scalar 1)
  h563 : env.vars 563 = some (.scalar (buffer + 40 + 9))
  h567 : env.vars 567 = some (.scalar (buffer + 56))
  h12 : env.vars 12 = some (.scalar vault)
  h533 : env.vars 533 = some (.scalar buffer)
  h574 : env.vars 574 = some (.scalar (buffer + 8))
  h578 : env.vars 578 = some (.scalar (buffer + 16))
  h19 : env.vars 19 = some (.scalar 1)
  h582 : env.vars 582 = some (.scalar (buffer + 24))
  h587 : env.vars 587 = some (.scalar (buffer + 32))
  h284 : env.vars 284 = some (.scalar 40)
  h289 : env.vars 289 = some (.scalar Err.illegalOwner)
  h175 : env.vars 175 = some (.scalar 80)
  h549 : env.vars 549 = some (.scalar 144)
  h72 : env.vars 72 = some (.scalar Err.invalidAccountData)
  h182 : env.vars 182 = some (.scalar 88)
  h11 : env.vars 11 = some (.scalar 8)
  h132 : env.vars 132 = some (.scalar (AccountView.keyPtr keyA))
  h133 : env.vars 133 = some (.scalar (AccountView.keyPtr keyB))
  h291 : env.vars 291 = some (.scalar 72)
  h137 : env.vars 137 = some (.scalar (AccountView.keyPtr keyC))
  h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient))
  h480 : env.vars 480 = some (.scalar bump)

/-- Complete actual Assign plus permanent initialization suffix, for every
System-key, native-call, owner and size outcome. Only live input representation
is assumed; no success or desired postcondition is a premise. -/
theorem all_outcomes (s : SvmState) (buffer seeds bump sp system vault recipient keyA keyB keyC programId : Ptr)
    (env : MonoEnv) (ready : Ready env buffer seeds bump system vault recipient keyA keyB keyC programId) :
    SourceCreationOutcome.Relates (action system vault recipient keyA keyB keyC programId seeds buffer bump)
      s ArtifactFrontier.code_483 env sp := by
  by_cases systemKey : Create.SystemKey s system
  · obtain ⟨checked, checks, unit, old, _⟩ :=
      SourceAssignmentSystem.accepts s sp system env [] ready.h257 ready.h261 ready.h265 ready.h269
        ready.h593 ready.h273 systemKey
    obtain ⟨wired, wire, frame, _⟩ :=
      SourceAssignmentWire.prepares s buffer seeds sp system vault programId checked [] unit
        ((old 537 (by decide)).trans ready.h537)
        ((old 478 (by decide)).trans ready.h478)
        ((old 541 (by decide)).trans ready.h541)
        ((old 278 (by decide)).trans ready.h278)
        ((old 535 (by decide)).trans ready.h535)
        ((old 550 (by decide)).trans ready.h550)
        ((old 106 (by decide)).trans ready.h106)
        ((old 554 (by decide)).trans ready.h554)
        ((old 504 (by decide)).trans ready.h504)
        ((old 558 (by decide)).trans ready.h558)
        ((old 26 (by decide)).trans ready.h26)
        ((old 563 (by decide)).trans ready.h563)
        ((old 567 (by decide)).trans ready.h567)
        ((old 12 (by decide)).trans ready.h12)
        ((old 533 (by decide)).trans ready.h533)
        ((old 257 (by decide)).trans ready.h257)
        ((old 574 (by decide)).trans ready.h574)
        ((old 578 (by decide)).trans ready.h578)
        ((old 19 (by decide)).trans ready.h19)
        ((old 582 (by decide)).trans ready.h582)
        ((old 587 (by decide)).trans ready.h587)
    have older (v : MonoVar) (small : v < 595) : wired.vars v = env.vars v :=
      (frame v (Nat.lt_trans small (by decide))).trans (old v small)
    have prepared := SourceHelpers.steps_trans checks wire
    cases call : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
      (Create.assignmentState s system vault programId seeds buffer) with
    | err error t =>
      refine Or.inr ⟨error,t,?_,?_⟩
      · simp only [action, Bind.bind, SolanaM.bind, SourceAssignmentCall.source_run s _ _ _ _ _ systemKey, call]
      · exact SourceHelpers.steps_trans prepared
          (SourceAssignmentCall.abort _ t buffer sp error wired []
            ((older 533 (by decide)).trans ready.h533)
            ((older 567 (by decide)).trans ready.h567)
            ((older 19 (by decide)).trans ready.h19)
            ((older 537 (by decide)).trans ready.h537) call)
    | ok rc t =>
      have source : action system vault recipient keyA keyB keyC programId seeds buffer bump s =
          SourceInitializationTail.finish vault recipient keyA keyB keyC programId bump rc t := by
        simp only [action, Bind.bind, SolanaM.bind, SourceAssignmentCall.source_run s _ _ _ _ _ systemKey, call]
      have result : SolanaM.runEntry (action system vault recipient keyA keyB keyC programId seeds buffer bump) s =
          SolanaM.runEntry (SourceInitializationTail.finish vault recipient keyA keyB keyC programId bump rc) t := by
        unfold SolanaM.runEntry
        rw [source]
      refine Or.inl ?_
      change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
      rw [result]
      refine SourceHelpers.steps_trans prepared (SourceHelpers.steps_trans
        (SourceAssignmentCall.normal _ t buffer sp rc wired []
          ((older 533 (by decide)).trans ready.h533)
          ((older 567 (by decide)).trans ready.h567)
          ((older 19 (by decide)).trans ready.h19)
          ((older 537 (by decide)).trans ready.h537) call) ?_)
      apply SourceInitializationTail.all_outcomes t sp vault recipient keyA keyB keyC programId bump rc
        (wired.bind 652 (.scalar rc)) rfl
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 273 (by decide)).trans ready.h273
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 12 (by decide)).trans ready.h12
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 284 (by decide)).trans ready.h284
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 106 (by decide)).trans ready.h106
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 289 (by decide)).trans ready.h289
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 175 (by decide)).trans ready.h175
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 549 (by decide)).trans ready.h549
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 72 (by decide)).trans ready.h72
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 182 (by decide)).trans ready.h182
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 11 (by decide)).trans ready.h11
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 132 (by decide)).trans ready.h132
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 133 (by decide)).trans ready.h133
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 291 (by decide)).trans ready.h291
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 137 (by decide)).trans ready.h137
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 472 (by decide)).trans ready.h472
      · simpa only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] using
          (older 480 (by decide)).trans ready.h480
  · refine Or.inl ?_
    have source : action system vault recipient keyA keyB keyC programId seeds buffer bump s =
        .err Err.incorrectProgramId s := by
      simp only [action, Bind.bind, SolanaM.bind, SourceAssignmentCall.source_rejects s _ _ _ _ _ systemKey]
    have result : SolanaM.runEntry (action system vault recipient keyA keyB keyC programId seeds buffer bump) s =
        (Err.incorrectProgramId,s) := by
      simp only [SolanaM.runEntry, source]
      rfl
    change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
    rw [result]
    exact SourceAssignmentSystem.rejects s sp system env ready.h257 ready.h261 ready.h265 ready.h269
      ready.h593 ready.h273 systemKey

end VaultV1.Proofs.SourceAssignmentComplete
