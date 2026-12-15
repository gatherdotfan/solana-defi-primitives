import VaultV1.Proofs.MachineOptimizerForward0Rows
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineOptimizerForward0Chunks
open ArtifactOptimizer MachineOptimizerForward0Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem chunk1 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 10).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk2 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 20).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk3 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 30).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk4 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 40).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk5 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 50).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk6 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 60).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk7 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 70).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk8 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 80).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk9 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 90).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk10 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 100).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk11 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 110).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk12 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 120).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk13 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 130).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk14 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 140).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk15 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 150).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk16 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 160).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk17 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 170).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk18 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 180).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk19 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 190).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk20 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 200).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk21 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 210).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk22 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 220).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk23 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 230).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk24 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 240).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk25 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 250).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk26 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 260).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk27 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 270).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk28 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 280).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk29 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 290).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk30 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 300).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk31 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 310).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
theorem chunk32 :
  (let s := certificate.entryTrace[0]!.1
   let fm := match certificate.entryTrace[0]!.2 with | .forwardOpt m _ => m | _ => []
   let reach := match certificate.entryTrace[0]!.2 with | .forwardOpt _ r => r | _ => []
   (((List.zip s.before.blocks.toList s.after.blocks.toList).drop 320).take 10).all (forwardRow fm reach s.before)) = true := by decide_cbv
end VaultV1.Proofs.MachineOptimizerForward0Chunks
