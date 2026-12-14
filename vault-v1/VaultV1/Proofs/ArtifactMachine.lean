import VaultV1.Program
import LeanSVM.Compiler.CertifiedEndToEnd

open Lean Lean.Elab.Command LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement

namespace VaultV1.Proofs.ArtifactMachine

/-! Literal data from the actual strict compiler, with finite static checks in
Lean's kernel. These facts identify the real frame geometry; they do not assume
or establish runtime access separation or machine execution. -/

private def defineLiteral (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe})

run_cmd do
  let r ← match compileEntrypointCertifiedStrict (← getEnv) ``VaultV1.entrypoint {} with
    | .error error => throwError error
    | .ok result => pure result
  defineLiteral `VaultV1.Proofs.ArtifactMachine.program (toTypeExpr Program) (toExpr r.optProg)
  defineLiteral `VaultV1.Proofs.ArtifactMachine.entryCert (toTypeExpr FuncCert) (toExpr r.entryCert)
  defineLiteral `VaultV1.Proofs.ArtifactMachine.helperCerts (toTypeExpr (List FuncCert)) (toExpr r.helperCerts)

def leafStatement : Stmt → Bool
  | .call .. | .syscall .. => false
  | _ => true

def leafFunction (f : Func) : Bool :=
  f.blocks.toList.all fun b => b.stmts.toList.all leafStatement

/-- The actual entry certificate reserves 448 source bytes and a 568-byte
backend frame. The 44 allocation spills reuse the 120-byte spill region. -/
theorem entry_geometry : fcBase entryCert = 448 ∧ fcTotal entryCert = 568 ∧
    entryCert.alloc.spillCount = 44 := by decide +kernel

theorem entry_function : entryCert.func = program.entry := by rfl

theorem helper_functions : helperCerts.map FuncCert.func = program.helpers.toList := by rfl

theorem helper_checks : helperCerts.all (fun fc =>
    fcBase fc == 0 && fcTotal fc == 0 && leafFunction fc.func) = true := by decide +kernel

/-- Every actual helper has no private spills, nested calls or syscalls. -/
theorem helper_geometry (fc : FuncCert) (member : fc ∈ helperCerts) :
    fcBase fc = 0 ∧ fcTotal fc = 0 ∧ leafFunction fc.func = true := by
  have checked := List.all_eq_true.mp helper_checks fc member
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using checked

/-- Every helper statement is ordinary; all host effects occur in the entry. -/
theorem helper_statement (fc : FuncCert) (member : fc ∈ helperCerts)
    (b : Block) (block : b ∈ fc.func.blocks.toList)
    (s : Stmt) (statement : s ∈ b.stmts.toList) : leafStatement s = true := by
  have checked := (helper_geometry fc member).2.2
  exact List.all_eq_true.mp (List.all_eq_true.mp checked b block) s statement

end VaultV1.Proofs.ArtifactMachine
