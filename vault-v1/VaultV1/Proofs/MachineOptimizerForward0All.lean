import VaultV1.Proofs.MachineOptimizerForward0Chunk0
import VaultV1.Proofs.MachineOptimizerForward0Chunks
open VaultV1.Proofs.ArtifactOptimizer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace VaultV1.Proofs.MachineOptimizerForward0All
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs MachineOptimizerForward0Rows
theorem partition :
  (let s := certificate.entryTrace[0]!.1
   let xs := List.zip s.before.blocks.toList s.after.blocks.toList
   xs = xs.take 10 ++
     (xs.drop 10).take 10 ++
     (xs.drop 20).take 10 ++
     (xs.drop 30).take 10 ++
     (xs.drop 40).take 10 ++
     (xs.drop 50).take 10 ++
     (xs.drop 60).take 10 ++
     (xs.drop 70).take 10 ++
     (xs.drop 80).take 10 ++
     (xs.drop 90).take 10 ++
     (xs.drop 100).take 10 ++
     (xs.drop 110).take 10 ++
     (xs.drop 120).take 10 ++
     (xs.drop 130).take 10 ++
     (xs.drop 140).take 10 ++
     (xs.drop 150).take 10 ++
     (xs.drop 160).take 10 ++
     (xs.drop 170).take 10 ++
     (xs.drop 180).take 10 ++
     (xs.drop 190).take 10 ++
     (xs.drop 200).take 10 ++
     (xs.drop 210).take 10 ++
     (xs.drop 220).take 10 ++
     (xs.drop 230).take 10 ++
     (xs.drop 240).take 10 ++
     (xs.drop 250).take 10 ++
     (xs.drop 260).take 10 ++
     (xs.drop 270).take 10 ++
     (xs.drop 280).take 10 ++
     (xs.drop 290).take 10 ++
     (xs.drop 300).take 10 ++
     (xs.drop 310).take 10 ++
     (xs.drop 320).take 10) := by decide +kernel

theorem rows_checked :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (List.zip s.before.blocks.toList s.after.blocks.toList).all (forwardRow fm reach s.before)) = true := by
  dsimp only
  rw [partition]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨MachineOptimizerForward0Chunk0.checked, MachineOptimizerForward0Chunks.chunk1, MachineOptimizerForward0Chunks.chunk2, MachineOptimizerForward0Chunks.chunk3, MachineOptimizerForward0Chunks.chunk4, MachineOptimizerForward0Chunks.chunk5, MachineOptimizerForward0Chunks.chunk6, MachineOptimizerForward0Chunks.chunk7, MachineOptimizerForward0Chunks.chunk8, MachineOptimizerForward0Chunks.chunk9, MachineOptimizerForward0Chunks.chunk10, MachineOptimizerForward0Chunks.chunk11, MachineOptimizerForward0Chunks.chunk12, MachineOptimizerForward0Chunks.chunk13, MachineOptimizerForward0Chunks.chunk14, MachineOptimizerForward0Chunks.chunk15, MachineOptimizerForward0Chunks.chunk16, MachineOptimizerForward0Chunks.chunk17, MachineOptimizerForward0Chunks.chunk18, MachineOptimizerForward0Chunks.chunk19, MachineOptimizerForward0Chunks.chunk20, MachineOptimizerForward0Chunks.chunk21, MachineOptimizerForward0Chunks.chunk22, MachineOptimizerForward0Chunks.chunk23, MachineOptimizerForward0Chunks.chunk24, MachineOptimizerForward0Chunks.chunk25, MachineOptimizerForward0Chunks.chunk26, MachineOptimizerForward0Chunks.chunk27, MachineOptimizerForward0Chunks.chunk28, MachineOptimizerForward0Chunks.chunk29, MachineOptimizerForward0Chunks.chunk30, MachineOptimizerForward0Chunks.chunk31, MachineOptimizerForward0Chunks.chunk32⟩
end VaultV1.Proofs.MachineOptimizerForward0All
