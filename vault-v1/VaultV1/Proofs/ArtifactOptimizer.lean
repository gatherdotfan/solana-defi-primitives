import VaultV1.Proofs.ArtifactFrontier
import VaultV1.Proofs.ArtifactMachine

open Lean Lean.Elab.Command LeanSVM LeanSVM.Compiler
namespace VaultV1.Proofs.ArtifactOptimizer

private def defineLiteral (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe})

run_cmd do
  let r ← match compileEntrypointCertifiedStrict (← getEnv) ``VaultV1.entrypoint {} with
    | .error error => throwError error
    | .ok result => pure result
  defineLiteral `VaultV1.Proofs.ArtifactOptimizer.certificate
    (toTypeExpr OptimizeProofs.OptProgramCert) (toExpr r.optCert)

end VaultV1.Proofs.ArtifactOptimizer
