import VaultV1.Proofs.SourceSquadsConfigurationOwnerTagAll
import VaultV1.Proofs.SourceSquadsConfigurationTagJoin
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwnerJoinAll

def joined (captured : MonoEnv) (s : SvmState) (ix multisig workspace : Ptr) : MonoEnv :=
  SourceSquadsConfigurationTagJoin.continuation captured
    (.scalar 72) (.scalar (multisig + 88)) (.scalar 0xf5a36cb6fb7efc2e)
    (.scalar (workspace + 24)) .erased (.scalar 0x6823e247cec48106)
    (.scalar (s.readU64 (multisig + 80))) (.scalar 0xa8b79cacd468bf2f)
    (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1))
    (.scalar 0x09af87c85e55b1b8)
    (.scalar (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127))

theorem all_outcomes (s : SvmState) (sp ix multisig workspace : Ptr)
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
    (jps : env.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
      ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_774 (joined captured s ix multisig workspace)
        [] ⟨s.mem,s.toMeta,sp⟩) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .ok () s ∧
      SourceSquadsModel.header multisig s =
        .ok (s.readU64 (multisig + 80),Squads.bumpOffset s multisig) s ∨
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
  rcases SourceSquadsConfigurationOwnerTagAll.all_outcomes s sp ix multisig workspace env
    h105 h19 h343 h42 h73 h72 h284 h11 h161 h168 h289 h278 h28 h175 h182
    h273 h339 h26 h6 with
    ⟨e1,t1,h349,h386,h390,h428,h426,h430,h359,h365,h371,h377,ejps,frame,
      marker,ownerOk,headerOk⟩ |
      ⟨illegal,marker,ownerBad⟩ | ⟨invalid,reason⟩
  · have join : e1.findJp 290 = some ⟨[291,292,293,294,295,296,297,298,299,300,301],
        ArtifactFrontier.code_774,captured.vars,captured.jps⟩ := by
      simp [MonoEnv.findJp,ejps,jps]
    have h339' := frame 339 (by decide) ▸ h339
    have t2 := SourceSquadsConfigurationTagJoin.jump s sp e1 captured
      (.scalar 72) (.scalar (multisig + 88)) (.scalar 0xf5a36cb6fb7efc2e)
      (.scalar (workspace + 24)) .erased (.scalar 0x6823e247cec48106)
      (.scalar (s.readU64 (multisig + 80))) (.scalar 0xa8b79cacd468bf2f)
      (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1))
      (.scalar 0x09af87c85e55b1b8)
      (.scalar (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127))
      join h339' h390 h371 h428 h426 h359 h386 h377 h349 h365 h430
    exact Or.inl ⟨SourceHelpers.steps_trans t1 t2,marker,ownerOk,headerOk⟩
  · exact Or.inr (Or.inl ⟨illegal,marker,ownerBad⟩)
  · exact Or.inr (Or.inr ⟨invalid,reason⟩)
end VaultV1.Proofs.SourceSquadsConfigurationOwnerJoinAll
