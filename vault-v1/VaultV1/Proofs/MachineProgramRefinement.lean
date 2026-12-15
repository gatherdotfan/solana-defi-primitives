import VaultV1.Proofs.MachineEntryIdentity
import VaultV1.Proofs.MachineEntryRefinement
import VaultV1.Proofs.MachineHelperIdentity
import VaultV1.Proofs.MachineHelperRefinement
open LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineProgramRefinement
open ArtifactMachine
theorem checked : validateProgramRefinement program entryCert helperCerts = true := by
  simp only [validateProgramRefinement]
  have entry := MachineEntryIdentity.checked
  have helpers := MachineHelperIdentity.checked
  simp only [Bool.and_eq_true] at entry helpers ⊢
  simp_all only [MachineEntryRefinement.checked,
    MachineHelperRefinement.checked, true_and, and_true]
  exact ⟨of_decide_eq_true entry.2, of_decide_eq_true helpers.2⟩

end VaultV1.Proofs.MachineProgramRefinement
