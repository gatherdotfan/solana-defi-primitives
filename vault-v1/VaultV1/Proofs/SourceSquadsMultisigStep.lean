import VaultV1.Proofs.SourceSquadsCustodyStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsMultisigStep

/-- Exhaustive first native result checks, actual custody marshalling, second
native derivation and guards, with native abort preservation. -/
theorem all_outcomes (s : SvmState) (buf sp multisig custody bumpOff workspace rc : Ptr) (env : MonoEnv)
    (h431 : env.vars 431 = some (.scalar (rc)))
    (h273 : env.vars 273 = some (.scalar (0)))
    (h42 : env.vars 42 = some (.scalar (multisig)))
    (h11 : env.vars 11 = some (.scalar (8)))
    (h380 : env.vars 380 = some (.scalar (buf + 120)))
    (h292 : env.vars 292 = some (.scalar (multisig + 88)))
    (h301 : env.vars 301 = some (.scalar (bumpOff)))
    (h376 : env.vars 376 = some (.scalar (buf + 49)))
    (h414 : env.vars 414 = some (.scalar (buf + 56 + 16)))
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
    (h180 : env.vars 180 = some (.scalar (4)))
    (h294 : env.vars 294 = some (.scalar (buf)))
    (h39 : env.vars 39 = some (.scalar (custody)))
    (h6 : env.vars 6 = some (.scalar (workspace)))
    : (∃ t next,
      SourceSquadsAddressModel.multisigChecks buf multisig custody bumpOff rc s = .ok () t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_585 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 435 = some (.scalar Err.invalidSeeds) ∧
      next.vars 472 = some (.scalar (custody + 8)) ∧
      next.vars 475 = some .erased ∧
      next.vars 476 = some (.scalar 184) ∧
      next.vars 477 = some (.scalar (workspace + 184)) ∧
      (∀ v, v < 431 → next.vars v = env.vars v) ∧ next.jps = env.jps) ∨
    ∃ error t, SourceSquadsAddressModel.multisigChecks buf multisig custody bumpOff rc s = .err error t ∧
      (MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨(if error == 0 then Err.customBase else error),t.mem,t.toMeta⟩) ∨
       MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_632 env [] ⟨s.mem,s.toMeta,sp⟩) .trapped) := by
  by_cases zero : rc = 0
  · subst rc
    by_cases canonical : readPubkey s (multisig + 8) = readPubkey s (buf + 120)
    · by_cases bump : s.mem (multisig + 88 + bumpOff) = s.mem (buf + 49)
      · obtain ⟨checked,checks,error,multisigKey,bumpPtr,unit,old,joins⟩ :=
          SourceSquadsGuards.multisig_accepts s buf sp multisig bumpOff env []
            h431 h273 h42 h11 h380 h292 h301 h376 canonical bump
        obtain ⟨wired,writes,slot48,slot56,written,frame,writeJoins⟩ :=
          SourceSquadsCustody.prepares s buf sp multisig checked []
            ((old 414 (by decide)).trans h414)
            multisigKey
            ((old 418 (by decide)).trans h418)
            ((old 336 (by decide)).trans h336)
            ((old 423 (by decide)).trans h423)
            ((old 372 (by decide)).trans h372)
            ((old 427 (by decide)).trans h427)
            ((old 302 (by decide)).trans h302)
            ((old 378 (by decide)).trans h378)
            ((old 373 (by decide)).trans h373)
            ((old 374 (by decide)).trans h374)
            ((old 377 (by decide)).trans h377)
            ((old 19 (by decide)).trans h19)
            unit
        have original (v : MonoVar) (small : v < 431) : wired.vars v = env.vars v :=
          (frame v (Nat.lt_trans small (by decide))).trans (old v small)
        have wireError : wired.vars 435 = some (.scalar Err.invalidSeeds) :=
          (frame 435 (by decide)).trans error
        have equation : SourceSquadsAddressModel.multisigChecks buf multisig custody bumpOff 0 s =
            SourceSquadsCustodyStep.action buf custody (SquadsAddresses.custodyPrepared s buf multisig) := by
          rw [SourceSquadsAddressModel.multisig_run]
          simp [canonical,bump,SourceSquadsCustodyStep.action]
        rcases SourceSquadsCustodyStep.all_outcomes (SquadsAddresses.custodyPrepared s buf multisig)
          buf sp custody workspace wired
          ((original 378 (by decide)).trans h378)
          ((original 180 (by decide)).trans h180)
          ((original 294 (by decide)).trans h294)
          ((original 380 (by decide)).trans h380)
          ((original 376 (by decide)).trans h376)
          ((original 273 (by decide)).trans h273)
          ((original 39 (by decide)).trans h39)
          ((original 11 (by decide)).trans h11)
          ((original 6 (by decide)).trans h6)
          wireError with accepted | rejected
        · obtain ⟨t,next,run,tail,key,unit,offset,buffer,tailFrame,tailJoins⟩ := accepted
          refine Or.inl ⟨t,next,equation.trans run,
            SourceHelpers.steps_trans checks (SourceHelpers.steps_trans writes tail),
            (tailFrame 435 (by decide)).trans wireError,key,unit,offset,buffer,?_,?_⟩
          · intro v small
            exact (tailFrame v (Nat.lt_trans small (by decide))).trans (original v small)
          · exact tailJoins.trans (writeJoins.trans joins)
        · obtain ⟨error,t,run,tail⟩ := rejected
          refine Or.inr ⟨error,t,equation.trans run,?_⟩
          rcases tail with normal | abort
          · exact Or.inl (SourceHelpers.steps_trans checks (SourceHelpers.steps_trans writes normal))
          · exact Or.inr (SourceHelpers.steps_trans checks (SourceHelpers.steps_trans writes abort))
      · refine Or.inr ⟨Err.invalidSeeds,s,?_,Or.inl ?_⟩
        · rw [SourceSquadsAddressModel.multisig_run]
          simp [canonical,bump]
        · exact SourceSquadsGuards.multisig_rejects_bump s buf sp multisig bumpOff env
            h431 h273 h42 h11 h380 h292 h301 h376 canonical bump
    · refine Or.inr ⟨Err.invalidSeeds,s,?_,Or.inl ?_⟩
      · rw [SourceSquadsAddressModel.multisig_run]
        simp [canonical]
      · exact SourceSquadsGuards.multisig_rejects_key s buf sp multisig env
          h431 h273 h42 h11 h380 canonical
  · refine Or.inr ⟨Err.invalidSeeds,s,?_,Or.inl ?_⟩
    · rw [SourceSquadsAddressModel.multisig_run]
      simp [zero]
    · exact SourceSquadsGuards.multisig_rejects_result s sp rc env h431 h273 zero

end VaultV1.Proofs.SourceSquadsMultisigStep
