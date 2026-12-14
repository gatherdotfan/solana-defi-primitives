import VaultV1.Proofs.MachineKeyStackFacts

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyStackCertificate
open ArtifactMachine MachineKeyStackFacts

def live505 : List BlockId := [290,292,294,296]
def live535 : List BlockId := [300]

def facts505 (bid : BlockId) : Bool := live505.contains bid
def facts535 (bid : BlockId) : Bool := live535.contains bid

noncomputable def checkBlock (r : VReg) (off : Int16)
    (facts : BlockId → Bool) (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    match findBlock? program.entry.blocks.toList target with
    | none => false
    | some tb => !facts target ||
        parameterFilter r tb.params
          (blockTransfer r off (facts b.id) b.stmts.toList)

theorem checked505 : facts505 0 = false ∧
    program.entry.blocks.toList.all (checkBlock 505 (-304) facts505) = true := by
  decide +kernel

theorem checked535 : facts535 0 = false ∧
    program.entry.blocks.toList.all (checkBlock 535 (-208) facts535) = true := by
  decide +kernel

theorem edge (r : VReg) (off : Int16) (facts : BlockId → Bool)
    (checked : program.entry.blocks.toList.all (checkBlock r off facts) = true)
    (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList)
    (tb : Block) (found : findBlock? program.entry.blocks.toList target = some tb)
    (live : facts target = true) :
    parameterFilter r tb.params
      (blockTransfer r off (facts b.id) b.stmts.toList) = true := by
  have all := List.all_eq_true.mp checked b member
  have selected := List.all_eq_true.mp all target successor
  simp only [found, live, Bool.not_true, Bool.false_or] at selected
  exact selected

end VaultV1.Proofs.MachineKeyStackCertificate
