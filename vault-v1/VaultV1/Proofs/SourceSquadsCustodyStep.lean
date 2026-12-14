import VaultV1.Proofs.SourceSquadsGuards
import VaultV1.Proofs.SourceSquadsAddressModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsCustodyStep

def action (buf custody : Ptr) : SolanaM Unit := do
  let result ← tryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49)
  SourceSquadsAddressModel.custodyChecks buf custody result

/-- The actual second Squads native call and all its explicit guards. Native
aborts remain traps; every normal accepted result reaches the initializer. -/
theorem all_outcomes (s : SvmState) (buf sp custody workspace : Ptr) (env : MonoEnv)
    (h378 : env.vars 378 = some (.scalar (buf + 56)))
    (h180 : env.vars 180 = some (.scalar 4))
    (h294 : env.vars 294 = some (.scalar buf))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h376 : env.vars 376 = some (.scalar (buf + 49)))
    (h273 : env.vars 273 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar custody))
    (h11 : env.vars 11 = some (.scalar 8))
    (h6 : env.vars 6 = some (.scalar workspace))
    (h435 : env.vars 435 = some (.scalar Err.invalidSeeds)) :
    (∃ t next,
      action buf custody s = .ok () t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_599 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_585 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 472 = some (.scalar (custody + 8)) ∧
      next.vars 475 = some .erased ∧
      next.vars 476 = some (.scalar 184) ∧
      next.vars 477 = some (.scalar (workspace + 184)) ∧
      (∀ v, v < 468 → next.vars v = env.vars v) ∧ next.jps = env.jps) ∨
    ∃ error t, action buf custody s = .err error t ∧
      (MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_599 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨(if error == 0 then Err.customBase else error),t.mem,t.toMeta⟩) ∨
       MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_599 env [] ⟨s.mem,s.toMeta,sp⟩) .trapped) := by
  cases call : sysTryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49) s with
  | err error t =>
    refine Or.inr ⟨error,t,?_,Or.inr ?_⟩
    · simp only [action,tryFindProgramAddress,Bind.bind,SolanaM.bind,call]
    · exact SourceSquadsPda.custody_abort s t buf sp error env [] h378 h180 h294 h380 h376 call
  | ok rc t =>
    have trace := SourceSquadsPda.custody_normal s t buf sp rc env [] h378 h180 h294 h380 h376 call
    have original (v : MonoVar) (small : v < 468) :
        (env.bind 468 (.scalar rc)).vars v = env.vars v := by
      simp only [SourceReserve.lookup_bind,show v ≠ 468 from Nat.ne_of_lt small,↓reduceIte]
    have equation : action buf custody s = SourceSquadsAddressModel.custodyChecks buf custody rc t := by
      simp only [action,tryFindProgramAddress,Bind.bind,SolanaM.bind,call]
    by_cases zero : rc = 0
    · subst rc
      by_cases canonical : readPubkey t (custody + 8) = readPubkey t (buf + 120)
      · obtain ⟨next,guardTrace,key,unit,offset,buffer,old,joins⟩ :=
          SourceSquadsGuards.custody_accepts t buf sp custody workspace (env.bind 468 (.scalar 0)) []
            (by rfl) ((original 273 (by decide)).trans h273)
            ((original 39 (by decide)).trans h39) ((original 11 (by decide)).trans h11)
            ((original 380 (by decide)).trans h380) ((original 6 (by decide)).trans h6) canonical
        refine Or.inl ⟨t,next,?_,SourceHelpers.steps_trans trace guardTrace,key,unit,offset,buffer,?_,joins⟩
        · rw [equation,SourceSquadsAddressModel.custody_run]
          simp [canonical]
        · intro v small
          exact (old v small).trans (original v small)
      · refine Or.inr ⟨Err.invalidSeeds,t,?_,Or.inl ?_⟩
        · rw [equation,SourceSquadsAddressModel.custody_run]
          simp [canonical]
        · exact SourceHelpers.steps_trans trace
            (SourceSquadsGuards.custody_rejects_key t buf sp custody (env.bind 468 (.scalar 0))
              (by rfl) ((original 273 (by decide)).trans h273)
              ((original 39 (by decide)).trans h39) ((original 11 (by decide)).trans h11)
              ((original 380 (by decide)).trans h380) ((original 435 (by decide)).trans h435) canonical)
    · refine Or.inr ⟨Err.invalidSeeds,t,?_,Or.inl ?_⟩
      · rw [equation,SourceSquadsAddressModel.custody_run]
        simp [zero]
      · exact SourceHelpers.steps_trans trace
          (SourceSquadsGuards.custody_rejects_result t sp rc (env.bind 468 (.scalar rc))
            (by rfl) ((original 273 (by decide)).trans h273) ((original 435 (by decide)).trans h435) zero)

end VaultV1.Proofs.SourceSquadsCustodyStep
