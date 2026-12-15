import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
open VaultV1.Proofs.ArtifactMachine
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
namespace VaultV1.Proofs.MachineFunctionPrefixes
theorem entry_prefix : entryCert.func.labelPrefix = "" := by decide_cbv
theorem actual_helper_prefixes :
  helperCerts.map (fun fc => fc.func.labelPrefix) =
  ["fn_0_", "fn_1_", "fn_2_", "fn_3_", "fn_4_", "fn_5_"] := by decide_cbv

end VaultV1.Proofs.MachineFunctionPrefixes
