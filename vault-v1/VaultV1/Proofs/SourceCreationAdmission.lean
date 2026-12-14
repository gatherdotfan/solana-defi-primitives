import VaultV1.Proofs.SourceCreationFrontStep
import VaultV1.Proofs.SourceInstructionsComplete
import VaultV1.Proofs.SourceCreationAccountStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAdmission

def action (vault recipient keyA keyB keyC system instructions programId : Ptr) : SolanaM Unit := do
  SourceCreationModel.front vault keyA keyB keyC
  requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId
  SourceCreationAccountModel.checks vault recipient system

structure Ready (env : MonoEnv) (vault recipient keyA keyB keyC system instructions programId : Ptr) : Prop where
  h12 : env.vars 12 = some (.scalar (vault))
  h103 : env.vars 103 = some (.scalar (2))
  h109 : env.vars 109 = some .erased
  h28 : env.vars 28 = some (.scalar (0))
  h45 : env.vars 45 = some (.scalar (keyA))
  h19 : env.vars 19 = some (.scalar (1))
  h48 : env.vars 48 = some (.scalar (keyB))
  h51 : env.vars 51 = some (.scalar (keyC))
  h11 : env.vars 11 = some (.scalar (8))
  h57 : env.vars 57 = some (.scalar (instructions))
  h73 : env.vars 73 = some (.scalar (255))
  h72 : env.vars 72 = some (.scalar (Err.invalidAccountData))
  h106 : env.vars 106 = some (.scalar (programId))
  h26 : env.vars 26 = some (.scalar (1))
  h54 : env.vars 54 = some (.scalar (system))
  h39 : env.vars 39 = some (.scalar (recipient))

structure Post (s : SvmState) (env : MonoEnv) (keyA keyB keyC system instructions : Ptr) : Prop where
  sysvar : SourceInstructionsComplete.Post s instructions env
  h132 : env.vars 132 = some (.scalar (keyA + 8))
  h133 : env.vars 133 = some (.scalar (keyB + 8))
  h137 : env.vars 137 = some (.scalar (keyC + 8))
  h257 : env.vars 257 = some (.scalar (system + 8))
  h261 : env.vars 261 = some (.scalar (system + 8 + 8))
  h265 : env.vars 265 = some (.scalar (system + 8 + 16))
  h269 : env.vars 269 = some (.scalar (system + 8 + 24))
  h273 : env.vars 273 = some (.scalar (0))
  h278 : env.vars 278 = some (.scalar (3))
  h284 : env.vars 284 = some (.scalar (40))
  h289 : env.vars 289 = some (.scalar (Err.illegalOwner))
  h324 : env.vars 324 = some .erased

/-- Complete actual read-only creation admission: signer/distinct-key checks,
Instructions sysvar authentication, and System/account guards. No valid policy,
signature, owner, or successful-run premise is assumed. -/
theorem all_outcomes (s : SvmState) (sp vault recipient keyA keyB keyC system instructions programId : Ptr)
    (env : MonoEnv) (ready : Ready env vault recipient keyA keyB keyC system instructions programId) :
    (∃ next, action vault recipient keyA keyB keyC system instructions programId s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_959 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      Post s next keyA keyB keyC system instructions ∧
      (∀ v, v < 111 → next.vars v = env.vars v) ∧
      (∀ j, j ≠ 290 → next.findJp j = env.findJp j) ∧
      (∃ captured : MonoEnv,
        next.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
          ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps ∧
        ∀ v, v < 290 → captured.vars v = next.vars v)) ∨
    ∃ error, error ≠ 0 ∧ action vault recipient keyA keyB keyC system instructions programId s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  rcases SourceCreationFrontStep.all_outcomes s sp vault keyA keyB keyC env
    ready.h12 ready.h103 ready.h109 ready.h28 ready.h45 ready.h19 ready.h48 ready.h51 ready.h11 ready.h72
    with accepted | rejected
  · obtain ⟨front,frontRun,frontTrace,a,b,c,unit,signatureError,frontFrame,frontJoins⟩ := accepted
    rcases SourceInstructionsComplete.all_outcomes s sp instructions (keyA + 8) (keyB + 8) (keyC + 8) programId front
      ((frontFrame 57 (by decide)).trans ready.h57)
      unit
      ((frontFrame 73 (by decide)).trans ready.h73)
      ((frontFrame 11 (by decide)).trans ready.h11)
      ((frontFrame 103 (by decide)).trans ready.h103)
      ((frontFrame 19 (by decide)).trans ready.h19)
      ((frontFrame 26 (by decide)).trans ready.h26)
      ((frontFrame 28 (by decide)).trans ready.h28)
      ((frontFrame 106 (by decide)).trans ready.h106)
      a
      b
      c
      ((frontFrame 72 (by decide)).trans ready.h72)
      signatureError
      with accepted | rejected
    · obtain ⟨verified,verifyRun,verifyTrace,ipost,verifyFrame,verifyJoins⟩ := accepted
      have original (v : MonoVar) (small : v < 111) : verified.vars v = env.vars v :=
        (verifyFrame v (Nat.lt_trans small (by decide))).trans (frontFrame v small)
      rcases SourceCreationAccountStep.all_outcomes s sp vault recipient system verified
        ((original 54 (by decide)).trans ready.h54)
        ((original 11 (by decide)).trans ready.h11)
        ipost.h161
        ipost.h168
        ((original 28 (by decide)).trans ready.h28)
        ((original 39 (by decide)).trans ready.h39)
        ipost.h175
        ((original 12 (by decide)).trans ready.h12)
        ipost.h256
        ((original 72 (by decide)).trans ready.h72)
        with accepted | rejected
      · obtain ⟨next,accountRun,accountTrace,h257,h261,h265,h269,h273,h278,h284,h285,
          h302,h307,h312,h316,h321,h324,h289,accountFrame,captured,closure,capturedJoins,capturedFrame⟩ := accepted
        refine Or.inl ⟨next,?_,SourceHelpers.steps_trans frontTrace
          (SourceHelpers.steps_trans verifyTrace accountTrace),?_,?_,?_,⟨captured,closure,capturedFrame⟩⟩
        · simp only [action,Bind.bind,SolanaM.bind,frontRun,verifyRun,accountRun,AccountView.keyPtr,ABI.accKeyOffset]
        · constructor
          · constructor
            · exact (accountFrame 148 (by decide)).trans ipost.h148
            · exact (accountFrame 154 (by decide)).trans ipost.h154
            · exact (accountFrame 161 (by decide)).trans ipost.h161
            · exact (accountFrame 168 (by decide)).trans ipost.h168
            · exact (accountFrame 175 (by decide)).trans ipost.h175
            · exact (accountFrame 180 (by decide)).trans ipost.h180
            · exact (accountFrame 182 (by decide)).trans ipost.h182
            · exact (accountFrame 183 (by decide)).trans ipost.h183
            · exact (accountFrame 187 (by decide)).trans ipost.h187
            · exact (accountFrame 206 (by decide)).trans ipost.h206
            · exact (accountFrame 215 (by decide)).trans ipost.h215
            · exact (accountFrame 219 (by decide)).trans ipost.h219
            · exact (accountFrame 223 (by decide)).trans ipost.h223
            · exact (accountFrame 224 (by decide)).trans ipost.h224
            · exact (accountFrame 235 (by decide)).trans ipost.h235
            · exact (accountFrame 246 (by decide)).trans ipost.h246
            · exact (accountFrame 256 (by decide)).trans ipost.h256
          · exact (accountFrame 132 (by decide)).trans ((verifyFrame 132 (by decide)).trans a)
          · exact (accountFrame 133 (by decide)).trans ((verifyFrame 133 (by decide)).trans b)
          · exact (accountFrame 137 (by decide)).trans ((verifyFrame 137 (by decide)).trans c)
          · exact h257
          · exact h261
          · exact h265
          · exact h269
          · exact h273
          · exact h278
          · exact h284
          · exact h289
          · exact h324
        · intro v small
          exact (accountFrame v (Nat.lt_trans small (by decide))).trans (original v small)
        · intro j different
          calc
            next.findJp j = verified.findJp j := by
              simp [MonoEnv.findJp,closure,Ne.symm different,capturedJoins]
            _ = env.findJp j := (verifyJoins j).trans (frontJoins j)
      · obtain ⟨error,nonzero,run,trace⟩ := rejected
        refine Or.inr ⟨error,nonzero,?_,SourceHelpers.steps_trans frontTrace (SourceHelpers.steps_trans verifyTrace trace)⟩
        simp only [action,Bind.bind,SolanaM.bind,frontRun,verifyRun,run,AccountView.keyPtr,ABI.accKeyOffset]
    · obtain ⟨error,nonzero,run,trace⟩ := rejected
      refine Or.inr ⟨error,nonzero,?_,SourceHelpers.steps_trans frontTrace trace⟩
      simp only [action,Bind.bind,SolanaM.bind,frontRun,run,AccountView.keyPtr,ABI.accKeyOffset]
  · obtain ⟨error,nonzero,run,trace⟩ := rejected
    refine Or.inr ⟨error,nonzero,?_,trace⟩
    simp only [action,Bind.bind,SolanaM.bind,run]

theorem decomposition (buffer vault recipient multisig keyA keyB keyC system instructions ix programId : Ptr) :
    SourceCreationModel.body buffer vault recipient multisig keyA keyB keyC system instructions ix programId =
      (do
        action vault recipient keyA keyB keyC system instructions programId
        SourceCreationAccountModel.afterAccounts buffer vault recipient multisig keyA keyB keyC system ix programId) := by
  rw [SourceCreationModel.body,SourceCreationAccountModel.tail_decomposition]
  simp only [action,bind_assoc]

end VaultV1.Proofs.SourceCreationAdmission
