import VaultV1.Proofs.SourceSquadsConfigurationOwnerThresholdAll
import VaultV1.Proofs.SourceSquadsConfigurationTagComplete
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwnerTagAll

theorem all_outcomes (s : SvmState) (sp ix multisig workspace : Ptr) (env : MonoEnv)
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
    (h182 : env.vars 182 = some (.scalar 88))
    (h273 : env.vars 273 = some (.scalar 0))
    (h339 : env.vars 339 = some (.scalar 72))
    (h26 : env.vars 26 = some (.scalar 1))
    (h6 : env.vars 6 = some (.scalar workspace)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_816 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)) ∧
      next.vars 386 = some (.scalar (s.readU64 (multisig + 80))) ∧
      next.vars 390 = some (.scalar (multisig + 88)) ∧
      next.vars 428 = some (.scalar (workspace + 24)) ∧
      next.vars 426 = some .erased ∧
      next.vars 430 = some (.scalar
        (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127)) ∧
      next.vars 359 = some (.scalar 0x6823e247cec48106) ∧
      next.vars 365 = some (.scalar 0x09af87c85e55b1b8) ∧
      next.vars 371 = some (.scalar 0xf5a36cb6fb7efc2e) ∧
      next.vars 377 = some (.scalar 0xa8b79cacd468bf2f) ∧
      next.jps = env.jps ∧
      (∀ v, v < 347 → next.vars v = env.vars v) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .ok () s ∧
      SourceSquadsModel.header multisig s =
        .ok (s.readU64 (multisig + 80),Squads.bumpOffset s multisig) s) ∨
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
  rcases SourceSquadsConfigurationOwnerThresholdAll.all_outcomes s sp ix multisig env
    h105 h19 h343 h42 h73 h72 h284 h11 h161 h168 h289 h278 h28 h175 h182 h273 h339 with
    ⟨e1,t1,h349,h386,h390,_,h419,h359,h365,h371,h377,j1,f1,
      marker,ownerOk,executable,length,disc,zeroGood,threshold⟩ |
      ⟨illegal,marker,ownerBad⟩ | ⟨invalid,reason⟩
  · rcases SourceSquadsConfigurationTagComplete.all_outcomes s sp (multisig + 88)
      workspace e1 h390 h419 (f1 26 (by decide) ▸ h26)
      (f1 6 (by decide) ▸ h6) (f1 168 (by decide) ▸ h168)
      (f1 28 (by decide) ▸ h28) (f1 72 (by decide) ▸ h72) with
      ⟨e2,t2,h428,h426,h430,j2,f2,tagGood⟩ | ⟨bad,tagBad⟩
    · refine Or.inl ⟨e2,SourceHelpers.steps_trans t1 t2,?_,?_,?_,h428,h426,h430,
        f2 359 (by decide) ▸ h359,f2 365 (by decide) ▸ h365,
        f2 371 (by decide) ▸ h371,f2 377 (by decide) ▸ h377,
        j2.trans j1,?_,marker,ownerOk,?_⟩
      · exact f2 349 (by decide) ▸ h349
      · exact f2 386 (by decide) ▸ h386
      · exact f2 390 (by decide) ▸ h390
      · intro v small
        exact (f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)
      · simp [SourceSquadsModel.header_run,SvmState.readU8,AccountView.dataPtr,
          ABI.accDataOffset,Squads.bumpOffset,executable,length,disc,zeroGood,
          threshold]
        change s.mem (multisig + 88 + 94) ≤ 1 at tagGood
        exact tagGood
    · refine Or.inr (Or.inr ⟨SourceHelpers.steps_trans t1 bad,
        Or.inr ⟨marker,ownerOk,?_⟩⟩)
      simp [SourceSquadsModel.header_run,SvmState.readU8,AccountView.dataPtr,
        ABI.accDataOffset,executable,length,disc,zeroGood,threshold]
      change ¬s.mem (multisig + 88 + 94) ≤ 1 at tagBad
      exact Nat.lt_of_not_ge tagBad
  · exact Or.inr (Or.inl ⟨illegal,marker,ownerBad⟩)
  · exact Or.inr (Or.inr ⟨invalid,reason⟩)
end VaultV1.Proofs.SourceSquadsConfigurationOwnerTagAll
