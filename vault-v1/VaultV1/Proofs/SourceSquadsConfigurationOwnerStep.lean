import VaultV1.Proofs.SourceSquadsConfigurationPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwnerStep

/-- The actual public creation continuation reads the custody index, rejects a
duplicate multisig marker, and verifies all four fixed Squads program-ID owner
words on this accepted path. No source-to-Mono outcome is assumed. -/
theorem accepts (s : SvmState) (sp ix multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h105 : env.vars 105 = some (.scalar ix))
    (h19 : env.vars 19 = some (.scalar 1))
    (h343 : env.vars 343 = some .erased)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h73 : env.vars 73 = some (.scalar 255))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (marker : s.mem multisig = ABI.nonDupMarker)
    (w0 : s.readU64 (multisig + 40) = 0x6823e247cec48106)
    (w1 : s.readU64 (multisig + 48) = 0x09af87c85e55b1b8)
    (w2 : s.readU64 (multisig + 56) = 0xf5a36cb6fb7efc2e)
    (w3 : s.readU64 (multisig + 64) = 0xa8b79cacd468bf2f) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_870 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)) ∧
      next.vars 376 = some .erased ∧
      (∀ v, v < 347 → next.vars v = env.vars v) := by
  obtain ⟨e0,t0,index,erased,_,frame0⟩ :=
    SourceSquadsConfigurationPrefix.accepts s sp ix multisig env kont
      h105 h19 h343 h42 h73 marker
  obtain ⟨e1,t1,erased',_,frame1⟩ :=
    SourceSquadsConfigurationOwner.accepts_owner s sp multisig e0 kont
      ((frame0 42 (by decide)).trans h42)
      ((frame0 284 (by decide)).trans h284)
      ((frame0 11 (by decide)).trans h11)
      ((frame0 161 (by decide)).trans h161)
      ((frame0 168 (by decide)).trans h168)
      erased w0 w1 w2 w3
  refine ⟨e1, SourceHelpers.steps_trans t0 t1,
    (frame1 349 (by decide)).trans index, erased', ?_⟩
  intro v small
  exact (frame1 v (Nat.lt_trans small (by decide))).trans (frame0 v small)

end VaultV1.Proofs.SourceSquadsConfigurationOwnerStep
