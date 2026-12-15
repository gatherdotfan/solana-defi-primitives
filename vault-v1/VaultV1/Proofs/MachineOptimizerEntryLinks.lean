import VaultV1.Proofs.ArtifactOptimizer
open VaultV1.Proofs.ArtifactFrontier VaultV1.Proofs.ArtifactOptimizer VaultV1.Proofs.ArtifactMachine
namespace VaultV1.Proofs.MachineOptimizerEntryLinks
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem start : target.entry = certificate.entryTrace[0]!.1.before := by rfl
theorem edge01 : certificate.entryTrace[0]!.1.after = certificate.entryTrace[1]!.1.before := by rfl
theorem edge12 : certificate.entryTrace[1]!.1.after = certificate.entryTrace[2]!.1.before := by rfl
theorem edge23 : certificate.entryTrace[2]!.1.after = certificate.entryTrace[3]!.1.before := by rfl
theorem edge34 : certificate.entryTrace[3]!.1.after = certificate.entryTrace[4]!.1.before := by rfl
theorem edge45 : certificate.entryTrace[4]!.1.after = certificate.entryTrace[5]!.1.before := by rfl
theorem finish : certificate.entryTrace[5]!.1.after = program.entry := by rfl
end VaultV1.Proofs.MachineOptimizerEntryLinks
