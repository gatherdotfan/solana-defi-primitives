import VaultV1.Proofs.MachineKeyCopyDestination

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeySourceCertificate
open ArtifactMachine MachineScalarFacts

def formula : VReg → Formula
  | 228 => .imm 228 .add64 173 8
  | 229 => .imm 229 .add64 174 8
  | 231 => .imm 231 .add64 175 8
  | 530 => .imm 530 .add64 171 8
  | _ => .u16 265

def groups : List (List BlockId × List VReg) :=
  [([137], [228,229]),
   ([139,141,144,146,148,150,152,154,156,158,160,162,164,166,168,169,172,173,176,177,180,181,182,183,185,187,189,191,193,194,195,197,199,200,201,202,204,206,207,209,211,213,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,251,252,254,256,257,259,261,264,266,268,270,271,274,275,278,279,282,284,286,288,290,292,294,296], [228,229,231]),
   ([298,300,302,304,305,306,307,308,309,311,312,313,314,315,316,318,320],
      [228,229,231,530])]

def facts (bid : BlockId) : List Formula :=
  (((groups.flatMap fun (ids, regs) => ids.map fun id => (id,regs)).lookup bid).getD []).map formula

noncomputable def checkBlock (b : Block) : Bool :=
  b.term.succs.toList.all (fun target => match findBlock? program.entry.blocks.toList target with
    | none => false
    | some tb => (facts target).all (fun f =>
      (parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList)).contains f))

/-- Finite dataflow certificate for four live account-key pointers. The
kernel checks every optimized CFG edge and SSA parameter binding. -/
theorem checked : facts 0 = [] ∧ program.entry.blocks.toList.all checkBlock = true := by
  decide +kernel

theorem edge (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList) (tb : Block)
    (found : findBlock? program.entry.blocks.toList target = some tb)
    (f : Formula) (fact : f ∈ facts target) :
    f ∈ parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList) := by
  have all := List.all_eq_true.mp checked.2 b member
  have selected := List.all_eq_true.mp all target successor
  simp only [found] at selected
  exact List.contains_iff_mem.mp (List.all_eq_true.mp selected f fact)

end VaultV1.Proofs.MachineKeySourceCertificate
