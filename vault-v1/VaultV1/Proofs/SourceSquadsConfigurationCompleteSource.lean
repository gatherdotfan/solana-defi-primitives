import VaultV1.Proofs.SourceSquadsConfigurationOwnerJoinAll
import VaultV1.Proofs.SourceSquadsConfigurationMembersComplete
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationCompleteSource

theorem all_outcomes (s : SvmState) (sp ix multisig workspace keyA keyB keyC : Ptr)
    (env captured : MonoEnv)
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
    (h6 : env.vars 6 = some (.scalar workspace))
    (h224 : env.vars 224 = some (.scalar 99))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (jps : env.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
      ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps)
    (capturedFrame : ∀ v, v < 290 → captured.vars v = env.vars v) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_684 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 302 = some (.scalar 5) ∧
      next.vars 336 = some (.scalar 32) ∧
      next.vars 348 = some .erased ∧
      (∀ v, v < 302 → next.vars v =
        (SourceSquadsConfigurationOwnerJoinAll.joined captured s ix multisig workspace).vars v) ∧
      Squads.validateCurrentConfiguration multisig keyA keyB keyC s =
        .ok (Squads.bumpOffset s multisig) s) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) ∧
      Squads.validateCurrentConfiguration multisig keyA keyB keyC s =
        .err Err.illegalOwner s ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      Squads.validateCurrentConfiguration multisig keyA keyB keyC s =
        .err Err.invalidAccountData s := by
  let joined := SourceSquadsConfigurationOwnerJoinAll.joined captured s ix multisig workspace
  have bumpEq : Squads.bumpOffset s multisig =
      (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127) := by
    simp [Squads.bumpOffset,AccountView.dataPtr,ABI.accDataOffset,beq_iff_eq]
  rcases SourceSquadsConfigurationOwnerJoinAll.all_outcomes s sp ix multisig workspace
    env captured h105 h19 h343 h42 h73 h72 h284 h11 h161 h168 h289 h278
    h28 h175 h182 h273 h339 h26 h6 jps with
      ⟨accepted,marker,ownerOk,headerOk⟩ |
        ⟨illegal,marker,ownerBad⟩ | ⟨invalid,reason⟩
  · have fields := SourceSquadsConfigurationTagJoin.fields captured
      (.scalar 72) (.scalar (multisig + 88)) (.scalar 0xf5a36cb6fb7efc2e)
      (.scalar (workspace + 24)) .erased (.scalar 0x6823e247cec48106)
      (.scalar (s.readU64 (multisig + 80))) (.scalar 0xa8b79cacd468bf2f)
      (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1))
      (.scalar 0x09af87c85e55b1b8)
      (.scalar (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127))
    change joined.vars 291 = _ ∧ joined.vars 292 = _ ∧
      joined.vars 293 = _ ∧ joined.vars 294 = _ ∧ joined.vars 295 = _ ∧
      joined.vars 296 = _ ∧ joined.vars 297 = _ ∧ joined.vars 298 = _ ∧
      joined.vars 299 = _ ∧ joined.vars 300 = _ ∧ joined.vars 301 = _ ∧
      joined.jps = captured.jps ∧ (∀ v, v < 291 → joined.vars v = captured.vars v) at fields
    rcases fields with ⟨_,f292,_,_,f295,_,f297,_,_,_,f301,_,low⟩
    have lowField (v : Nat) (hv : v < 290) : joined.vars v = env.vars v :=
      (low v (Nat.lt_trans hv (by decide))).trans (capturedFrame v hv)
    rcases SourceSquadsConfigurationMembersComplete.all_outcomes s sp (multisig + 88)
      keyA keyB keyC
      (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
      (s.readU64 (multisig + 80)) joined
      f301 (lowField 224 (by decide) ▸ h224) f297 f292
      (lowField 19 (by decide) ▸ h19) f295
      (lowField 72 (by decide) ▸ h72)
      (lowField 132 (by decide) ▸ h132)
      (lowField 133 (by decide) ▸ h133)
      (lowField 137 (by decide) ▸ h137)
      (lowField 28 (by decide) ▸ h28) with
      ⟨next,trace,h302,h336,h348,frame,membersOk,permissionsOk⟩ |
        ⟨bad,memberReason⟩
    · refine Or.inl ⟨next,SourceHelpers.steps_trans accepted trace,
        h302,h336,h348,frame,?_⟩
      rw [SourceSquadsModel.configuration_run]
      simp only [marker,↓reduceIte,ownerOk,headerOk]
      rw [bumpEq]
      simp only [AccountView.dataPtr,ABI.accDataOffset,membersOk,permissionsOk]
    · refine Or.inr (Or.inr ⟨SourceHelpers.steps_trans accepted bad,?_⟩)
      rcases memberReason with membersBad | ⟨membersOk,permissionsBad⟩
      · rw [SourceSquadsModel.configuration_run]
        simp only [marker,↓reduceIte,ownerOk,headerOk]
        rw [bumpEq]
        simp only [AccountView.dataPtr,ABI.accDataOffset,membersBad]
      · rw [SourceSquadsModel.configuration_run]
        simp only [marker,↓reduceIte,ownerOk,headerOk]
        rw [bumpEq]
        simp only [AccountView.dataPtr,ABI.accDataOffset,membersOk,permissionsBad]
  · refine Or.inr (Or.inl ⟨illegal,?_⟩)
    simp only [SourceSquadsModel.configuration_run,marker,↓reduceIte,ownerBad]
  · refine Or.inr (Or.inr ⟨invalid,?_⟩)
    rcases reason with markerBad | ⟨marker,ownerOk,headerBad⟩
    · simp only [SourceSquadsModel.configuration_run,markerBad,↓reduceIte]
    · simp only [SourceSquadsModel.configuration_run,marker,↓reduceIte,
        ownerOk,headerBad]
end VaultV1.Proofs.SourceSquadsConfigurationCompleteSource
