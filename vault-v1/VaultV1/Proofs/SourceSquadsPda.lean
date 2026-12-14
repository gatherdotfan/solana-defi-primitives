import VaultV1.Proofs.SourceSquadsPreparation
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsPda

/-- The actual multisig PDA site preserves its real native normal outcome. -/
theorem multisig_normal (s t : SvmState) (buf sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 378 = some (.scalar (buf + 56)))
    (count : env.vars 278 = some (.scalar 3))
    (program : env.vars 294 = some (.scalar buf))
    (address : env.vars 380 = some (.scalar (buf + 120)))
    (bump : env.vars 376 = some (.scalar (buf + 49)))
    (run : sysTryFindProgramAddress (buf + 56) 3 buf (buf + 120) (buf + 49) s = .ok rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_633 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_632 (env.bind 431 (.scalar rc)) kont ⟨t.mem,t.toMeta,sp⟩) :=
  .step (.letVal (SourceHostCalls.pda_ok _ _ env 378 278 294 380 376
    (buf + 56) 3 buf (buf + 120) (buf + 49) s t sp rc
    seeds count program address bump run)) (.refl _)

/-- The actual multisig PDA site preserves its real native abort outcome. -/
theorem multisig_abort (s t : SvmState) (buf sp error : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 378 = some (.scalar (buf + 56)))
    (count : env.vars 278 = some (.scalar 3))
    (program : env.vars 294 = some (.scalar buf))
    (address : env.vars 380 = some (.scalar (buf + 120)))
    (bump : env.vars 376 = some (.scalar (buf + 49)))
    (run : sysTryFindProgramAddress (buf + 56) 3 buf (buf + 120) (buf + 49) s = .err error t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_633 env kont ⟨s.mem,s.toMeta,sp⟩)
      .trapped :=
  .step (.letTrap (SourceHostCalls.pda_abort _ _ env 378 278 294 380 376
    (buf + 56) 3 buf (buf + 120) (buf + 49) s t sp error
    seeds count program address bump run)) (.refl _)

/-- The actual custody PDA site preserves its real native normal outcome. -/
theorem custody_normal (s t : SvmState) (buf sp rc : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 378 = some (.scalar (buf + 56)))
    (count : env.vars 180 = some (.scalar 4))
    (program : env.vars 294 = some (.scalar buf))
    (address : env.vars 380 = some (.scalar (buf + 120)))
    (bump : env.vars 376 = some (.scalar (buf + 49)))
    (run : sysTryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49) s = .ok rc t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_599 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_598 (env.bind 468 (.scalar rc)) kont ⟨t.mem,t.toMeta,sp⟩) :=
  .step (.letVal (SourceHostCalls.pda_ok _ _ env 378 180 294 380 376
    (buf + 56) 4 buf (buf + 120) (buf + 49) s t sp rc
    seeds count program address bump run)) (.refl _)

/-- The actual custody PDA site preserves its real native abort outcome. -/
theorem custody_abort (s t : SvmState) (buf sp error : Ptr) (env : MonoEnv) (kont : MonoKont)
    (seeds : env.vars 378 = some (.scalar (buf + 56)))
    (count : env.vars 180 = some (.scalar 4))
    (program : env.vars 294 = some (.scalar buf))
    (address : env.vars 380 = some (.scalar (buf + 120)))
    (bump : env.vars 376 = some (.scalar (buf + 49)))
    (run : sysTryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49) s = .err error t) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_599 env kont ⟨s.mem,s.toMeta,sp⟩)
      .trapped :=
  .step (.letTrap (SourceHostCalls.pda_abort _ _ env 378 180 294 380 376
    (buf + 56) 4 buf (buf + 120) (buf + 49) s t sp error
    seeds count program address bump run)) (.refl _)

end VaultV1.Proofs.SourceSquadsPda
