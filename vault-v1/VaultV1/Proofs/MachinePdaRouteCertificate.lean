import VaultV1.Proofs.MachinePdaSecondPrefixFrame

open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaRouteCertificate
open ArtifactMachine

/-- The only incoming edges to the three inter-PDA blocks form the literal
288 → 290 → 292 → 294 chain. Branches to error block 326 are excluded. -/
def checkEdge (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    if target == 290 then b.id == 288
    else if target == 292 then b.id == 290
    else if target == 294 then b.id == 292
    else true

theorem checked : program.entry.blocks.toList.all checkEdge = true := by
  decide +kernel

theorem incoming (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (edge : target ∈ b.term.succs.toList) :
    (target = 290 → b.id = 288) ∧
    (target = 292 → b.id = 290) ∧
    (target = 294 → b.id = 292) := by
  have atBlock := List.all_eq_true.mp checked b member
  have atEdge := List.all_eq_true.mp atBlock target edge
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  · intro eq
    subst target
    simpa [checkEdge] using atEdge

def custodySite (b : Block) : Bool :=
  b.stmts.toList.all fun s => match s with
  | .syscall _ "sol_try_find_program_address" args =>
      if args == #[503,258,445,505,501] then b.id == 294 else true
  | _ => true

theorem checked_custody_site : program.entry.blocks.toList.all custodySite = true := by
  decide +kernel

theorem custody_block (b : Block) (member : b ∈ program.entry.blocks.toList)
    (dst : Option VReg)
    (present : Stmt.syscall dst "sol_try_find_program_address"
      #[503,258,445,505,501] ∈ b.stmts.toList) : b.id = 294 := by
  have all := List.all_eq_true.mp checked_custody_site b member
  have selected := List.all_eq_true.mp all _ present
  simpa [custodySite] using selected

end VaultV1.Proofs.MachinePdaRouteCertificate
