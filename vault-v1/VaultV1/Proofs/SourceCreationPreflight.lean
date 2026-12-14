import VaultV1.Proofs.SourceCreationAdmission
import VaultV1.Proofs.SourceCreationRentStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationPreflight

def action (buffer vault recipient keyA keyB keyC system instructions programId : Ptr) : SolanaM Unit := do
  SourceCreationAdmission.action vault recipient keyA keyB keyC system instructions programId
  SourceCreationRentStep.action buffer vault

private theorem post_frame (s : SvmState) (env next : MonoEnv) (keyA keyB keyC system instructions : Ptr)
    (post : SourceCreationAdmission.Post s env keyA keyB keyC system instructions)
    (frame : ∀ v, v < 326 → next.vars v = env.vars v) :
    SourceCreationAdmission.Post s next keyA keyB keyC system instructions := by
  constructor
  · constructor
    · exact (frame 148 (by decide)).trans post.sysvar.h148
    · exact (frame 154 (by decide)).trans post.sysvar.h154
    · exact (frame 161 (by decide)).trans post.sysvar.h161
    · exact (frame 168 (by decide)).trans post.sysvar.h168
    · exact (frame 175 (by decide)).trans post.sysvar.h175
    · exact (frame 180 (by decide)).trans post.sysvar.h180
    · exact (frame 182 (by decide)).trans post.sysvar.h182
    · exact (frame 183 (by decide)).trans post.sysvar.h183
    · exact (frame 187 (by decide)).trans post.sysvar.h187
    · exact (frame 206 (by decide)).trans post.sysvar.h206
    · exact (frame 215 (by decide)).trans post.sysvar.h215
    · exact (frame 219 (by decide)).trans post.sysvar.h219
    · exact (frame 223 (by decide)).trans post.sysvar.h223
    · exact (frame 224 (by decide)).trans post.sysvar.h224
    · exact (frame 235 (by decide)).trans post.sysvar.h235
    · exact (frame 246 (by decide)).trans post.sysvar.h246
    · exact (frame 256 (by decide)).trans post.sysvar.h256
  · exact (frame 132 (by decide)).trans post.h132
  · exact (frame 133 (by decide)).trans post.h133
  · exact (frame 137 (by decide)).trans post.h137
  · exact (frame 257 (by decide)).trans post.h257
  · exact (frame 261 (by decide)).trans post.h261
  · exact (frame 265 (by decide)).trans post.h265
  · exact (frame 269 (by decide)).trans post.h269
  · exact (frame 273 (by decide)).trans post.h273
  · exact (frame 278 (by decide)).trans post.h278
  · exact (frame 284 (by decide)).trans post.h284
  · exact (frame 289 (by decide)).trans post.h289
  · exact (frame 324 (by decide)).trans post.h324

/-- Complete actual creation preflight through native Rent and funding checks.
Only live input bindings, the real parser's insufficient-funds continuation, and
workspace geometry are supplied; no authorization or accepted-policy premise. -/
theorem all_outcomes (s : SvmState) (buffer sp vault recipient keyA keyB keyC system instructions programId : Ptr)
    (env funds : MonoEnv)
    (ready : SourceCreationAdmission.Ready env vault recipient keyA keyB keyC system instructions programId)
    (pointer : env.vars 6 = some (.scalar buffer))
    (fundsJoin : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,funds.vars,funds.jps⟩)
    (nonzero : buffer ≠ 0) (low : buffer.toNat < ACC_MEM_LO.toNat) (aligned : buffer.toNat % 8 = 0) :
    (∃ t next raw, action buffer vault recipient keyA keyB keyC system instructions programId s = .ok () t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_901 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      SourceCreationAdmission.Post s next keyA keyB keyC system instructions ∧
      next.vars 338 = some (.scalar raw) ∧ next.vars 336 = some .erased ∧
      next.vars 339 = some (.scalar 72) ∧
      next.vars 340 = some (.scalar (vault + 72)) ∧
      next.vars 342 = some (.scalar (t.readU64 (vault + 72))) ∧
      next.vars 343 = some .erased ∧
      next.vars 344 = some (.scalar (retainedReserve raw)) ∧
      (∀ v, v < 111 → next.vars v = env.vars v) ∧
      (∃ captured : MonoEnv,
        next.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
          ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps ∧
        ∀ v, v < 290 → captured.vars v = next.vars v)) ∨
    ∃ error t, error ≠ 0 ∧ action buffer vault recipient keyA keyB keyC system instructions programId s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,t.mem,t.toMeta⟩) := by
  rcases SourceCreationAdmission.all_outcomes s sp vault recipient keyA keyB keyC system instructions programId env ready
    with accepted | rejected
  · obtain ⟨admitted,admissionRun,admissionTrace,post,frame,joins,captured,closure,capturedFrame⟩ := accepted
    rcases SourceCreationRentStep.all_outcomes s buffer sp vault admitted funds
      ((frame 6 (by decide)).trans pointer) ((frame 11 (by decide)).trans ready.h11) post.h273
      ((frame 12 (by decide)).trans ready.h12) ((joins 2 (by decide)).trans fundsJoin) nonzero low aligned
      with accepted | rejected
    · obtain ⟨t,next,raw,run,trace,h338,h336,h339,h340,h342,h343,h344,rframe,rjoins⟩ := accepted
      refine Or.inl ⟨t,next,raw,?_,SourceHelpers.steps_trans admissionTrace trace,
        post_frame s admitted next keyA keyB keyC system instructions post rframe,
        h338,h336,h339,h340,h342,h343,h344,?_,⟨captured,rjoins.trans closure,?_⟩⟩
      · simp only [action,Bind.bind,SolanaM.bind,admissionRun,run]
      · intro v small
        exact (rframe v (Nat.lt_trans small (by decide))).trans (frame v small)
      · intro v small
        exact (capturedFrame v small).trans (rframe v (Nat.lt_trans small (by decide))).symm
    · obtain ⟨error,t,nonzero,run,trace⟩ := rejected
      refine Or.inr ⟨error,t,nonzero,?_,SourceHelpers.steps_trans admissionTrace trace⟩
      simp only [action,Bind.bind,SolanaM.bind,admissionRun,run]
  · obtain ⟨error,nonzero,run,trace⟩ := rejected
    refine Or.inr ⟨error,s,nonzero,?_,trace⟩
    simp only [action,Bind.bind,SolanaM.bind,run]

theorem decomposition (buffer vault recipient multisig keyA keyB keyC system instructions ix programId : Ptr) :
    SourceCreationModel.body buffer vault recipient multisig keyA keyB keyC system instructions ix programId =
      (do
        action buffer vault recipient keyA keyB keyC system instructions programId
        SourceCreationFunding.afterFunding buffer vault recipient multisig keyA keyB keyC system ix programId) := by
  rw [SourceCreationAdmission.decomposition,SourceCreationRentStep.decomposition]
  simp only [action,bind_assoc]

end VaultV1.Proofs.SourceCreationPreflight
