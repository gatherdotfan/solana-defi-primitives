import VaultV1.Proofs.MachineKeyWorkspaceFacts

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyWorkspaceCertificate
open ArtifactMachine MachineKeyWorkspaceFacts

def liveBlocks : List BlockId :=
  [305,306,307,308,309,311,312,313,314,315,316,318,320]

def facts (bid : BlockId) : Bool := liveBlocks.contains bid

noncomputable def checkBlock (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    match findBlock? program.entry.blocks.toList target with
    | none => false
    | some tb => !facts target ||
        parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList)

/-- A finite dataflow certificate follows the stack address from the actual
optimized block 304 through every branch leading to the program-key copy. -/
theorem checked : facts 0 = false ∧
    program.entry.blocks.toList.all checkBlock = true := by decide +kernel

theorem edge (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList)
    (tb : Block) (found : findBlock? program.entry.blocks.toList target = some tb)
    (live : facts target = true) :
    parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList) = true := by
  have all := List.all_eq_true.mp checked.2 b member
  have selected := List.all_eq_true.mp all target successor
  simp only [found, live, Bool.not_true, Bool.false_or] at selected
  exact selected

end VaultV1.Proofs.MachineKeyWorkspaceCertificate
