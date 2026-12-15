import VaultV1.Proofs.MachineProgramRefinement
import VaultV1.Proofs.MachineEmissionCheck
import VaultV1.Proofs.MachineEntryPlacement
open LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.CertifiedEmission
namespace VaultV1.Proofs.MachineValidatorComposition
open ArtifactMachine
theorem checked
    (prologue : checkEntryPrologue entryCert = true)
    (entry : checkFunction program entryCert = true)
    (labels : checkLabels (certifiedInsns program entryCert helperCerts)
      (generateFuncCodeWithAlloc entryCert.func entryCert.alloc) 0 = true)
    (layout : checkFunctionLayout (certifiedInsns program entryCert helperCerts) entryCert 0 = true)
    (helpers : checkProgramHelpers program (certifiedInsns program entryCert helperCerts)
      (List.zip helperCerts program.helpers.toList)
      (generateFuncCodeWithAlloc entryCert.func entryCert.alloc).size = true) :
    validateMachineProgram program entryCert helperCerts = true := by
  simp only [validateMachineProgram, Bool.and_eq_true, and_assoc]
  exact ⟨MachineProgramRefinement.checked, MachineEmissionCheck.entry_emission,
    prologue, entry, MachineEntryPlacement.checked, labels, layout, helpers⟩
end VaultV1.Proofs.MachineValidatorComposition
