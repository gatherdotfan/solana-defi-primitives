import VaultV1.Proofs.ArtifactFrontier
open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.OptimizeProofs
namespace VaultV1.Proofs.MachineLowerStatic
open ArtifactFrontier
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
theorem mono : checkMonoProgram source = true := by decide_cbv
theorem kinds : checkFunctionKinds target = true := by decide_cbv
theorem rodata : checkRodataCert target target.rodataTables = true := by decide_cbv
end VaultV1.Proofs.MachineLowerStatic
