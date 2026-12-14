import VaultV1.Proofs.SourceSquadsConfigurationOwnerHeaderLengthAll
import VaultV1.Proofs.SourceSquadsConfigurationDiscriminator
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwnerDiscriminatorAll

theorem all_outcomes (s : SvmState) (sp ix multisig : Ptr) (env : MonoEnv)
    (h105 : env.vars 105 = some (.scalar ix))
    (h19 : env.vars 19 = some (.scalar 1))
    (h343 : env.vars 343 = some .erased)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h73 : env.vars 73 = some (.scalar 255))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (h278 : env.vars 278 = some (.scalar 3))
    (h28 : env.vars 28 = some (.scalar 0))
    (h175 : env.vars 175 = some (.scalar 80))
    (h182 : env.vars 182 = some (.scalar 88)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_853 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)) ∧
      next.vars 386 = some (.scalar (s.readU64 (multisig + 80))) ∧
      next.vars 390 = some (.scalar (multisig + 88)) ∧
      next.vars 393 = some .erased ∧
      next.vars 359 = some (.scalar 0x6823e247cec48106) ∧
      next.vars 365 = some (.scalar 0x09af87c85e55b1b8) ∧
      next.vars 371 = some (.scalar 0xf5a36cb6fb7efc2e) ∧
      next.vars 377 = some (.scalar 0xa8b79cacd468bf2f) ∧
      next.jps = env.jps ∧
      (∀ v, v < 347 → next.vars v = env.vars v) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .ok () s ∧
      s.mem (multisig + 3) = 0 ∧
      s.readU64 (multisig + 80) >= 100 ∧
      s.readU64 (multisig + 88) = Squads.multisigDiscriminator) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .err Err.illegalOwner s ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      (s.mem multisig ≠ ABI.nonDupMarker ∨
        (s.mem multisig = ABI.nonDupMarker ∧
         SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .ok () s ∧
         SourceSquadsModel.header multisig s = .err Err.invalidAccountData s)) := by
  rcases SourceSquadsConfigurationOwnerHeaderLengthAll.all_outcomes s sp ix multisig env
    h105 h19 h343 h42 h73 h72 h284 h11 h161 h168 h289 h278 h28 h175 with
    ⟨e1,t1,h349,h386,h387,h359,h365,h371,h377,j1,f1,marker,ownerOk,executable,length⟩ |
      ⟨illegal,marker,ownerBad⟩ | ⟨invalid,reason⟩
  · by_cases disc : s.readU64 (multisig + 88) = Squads.multisigDiscriminator
    · obtain ⟨e2,t2,h390,h393,j2,f2⟩ :=
        SourceSquadsConfigurationDiscriminator.accepts s sp multisig e1 []
          (f1 42 (by decide) ▸ h42) (f1 182 (by decide) ▸ h182)
          h387 disc
      refine Or.inl ⟨e2,SourceHelpers.steps_trans t1 t2,?_,?_,h390,h393,
        f2 359 (by decide) ▸ h359,f2 365 (by decide) ▸ h365,
        f2 371 (by decide) ▸ h371,f2 377 (by decide) ▸ h377,
        j2.trans j1,?_,marker,ownerOk,executable,length,disc⟩
      · exact f2 349 (by decide) ▸ h349
      · exact f2 386 (by decide) ▸ h386
      · intro v small
        exact (f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)
    · refine Or.inr (Or.inr ⟨SourceHelpers.steps_trans t1
        (SourceSquadsConfigurationDiscriminator.rejects s sp multisig e1
          (f1 42 (by decide) ▸ h42) (f1 182 (by decide) ▸ h182)
          h387 (f1 72 (by decide) ▸ h72) disc),Or.inr ⟨marker,ownerOk,?_⟩⟩)
      simp [SourceSquadsModel.header_run,SvmState.readU8,AccountView.dataPtr,
        ABI.accDataOffset,executable,length,disc]
  · exact Or.inr (Or.inl ⟨illegal,marker,ownerBad⟩)
  · exact Or.inr (Or.inr ⟨invalid,reason⟩)
end VaultV1.Proofs.SourceSquadsConfigurationOwnerDiscriminatorAll
