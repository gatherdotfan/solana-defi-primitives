import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineEmissionCheck
open ArtifactMachine
theorem entry_emission : checkEmission program.entry entryCert = true := by
  simp only [checkEmission, ArtifactMachine.entry_function, decide_eq_true_eq]
end VaultV1.Proofs.MachineEmissionCheck
