import VaultV1.Proofs.MachineKeySource309Facts

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeySource309Certificate
open ArtifactMachine MachineKeySource309Facts

def facts (bid : BlockId) : Bool := decide (182 ≤ bid ∧ bid ≤ 320)

def checkBlock (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    !facts target || blockTransfer (facts b.id) b.stmts.toList

theorem checked : facts 0 = false ∧
    program.entry.blocks.toList.all checkBlock = true := by decide +kernel

theorem params_absent : program.entry.blocks.toList.all (fun b =>
    !b.params.contains 309 && !b.params.contains 176) = true := by decide +kernel

theorem edge (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList)
    (live : facts target = true) :
    blockTransfer (facts b.id) b.stmts.toList = true := by
  have all := List.all_eq_true.mp checked.2 b member
  have selected := List.all_eq_true.mp all target successor
  simp only [live, Bool.not_true, Bool.false_or] at selected
  exact selected

end VaultV1.Proofs.MachineKeySource309Certificate
