import VaultV1.Proofs.MachineCpiDescriptorHelperFrame

open LeanSVM LeanSVM.Compiler
namespace VaultV1.Proofs.MachineCpiRouteCertificate
open ArtifactMachine

/-- Kernel-checked incoming edges for the only creation blocks between the
final descriptor writes and the two native System CPI sites. -/
def checkEdge (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    if target == 304 then b.id == 302
    else if target == 305 || target == 306 then b.id == 304
    else if target == 311 then b.id == 306
    else true

theorem checked : program.entry.blocks.toList.all checkEdge = true := by
  decide +kernel

theorem incoming (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (edge : target ∈ b.term.succs.toList) :
    (target = 304 → b.id = 302) ∧
    (target = 305 → b.id = 304) ∧
    (target = 306 → b.id = 304) ∧
    (target = 311 → b.id = 306) := by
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
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  · intro eq
    subst target
    simpa [checkEdge] using atEdge

/-- Every optimized native CPI instruction is located in one of these two
creation blocks. This is a finite inventory, not a reachability premise. -/
def cpiSite (b : Block) : Bool :=
  b.stmts.toList.all fun s => match s with
  | .syscall _ "sol_invoke_signed_c" _ => b.id == 304 || b.id == 311
  | _ => true

theorem checked_cpi_sites : program.entry.blocks.toList.all cpiSite = true := by
  decide +kernel

theorem cpi_block (b : Block) (member : b ∈ program.entry.blocks.toList)
    (dst : Option VReg) (args : Array VReg)
    (present : Stmt.syscall dst "sol_invoke_signed_c" args ∈ b.stmts.toList) :
    b.id = 304 ∨ b.id = 311 := by
  have all := List.all_eq_true.mp checked_cpi_sites b member
  have selected := List.all_eq_true.mp all _ present
  simpa [cpiSite] using selected

end VaultV1.Proofs.MachineCpiRouteCertificate
