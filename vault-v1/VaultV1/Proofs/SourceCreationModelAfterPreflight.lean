import VaultV1.Proofs.SourceCreationPreflight
import VaultV1.Proofs.SourceSquadsInitialization
open LeanSVM LeanSVM.Verify VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationModelAfterPreflight
theorem after_success (s t : SvmState)
    (buffer vault custody multisig keyA keyB keyC system instructions ix programId : Ptr)
    (run : SourceCreationPreflight.action buffer vault custody keyA keyB keyC system instructions programId s = .ok () t)
    (configRun : Squads.validateCurrentConfiguration multisig (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) t = .ok (Squads.bumpOffset t multisig) t) :
    SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId s =
      SourceSquadsInitialization.action (buffer + 24) buffer multisig custody vault keyA keyB keyC system
        programId (Squads.bumpOffset t multisig) (t.readU8 (ix + 1)) t := by
  rw [SourceCreationPreflight.decomposition]
  simp only [Bind.bind,SolanaM.bind,run,SourceCreationFunding.afterFunding,
    Squads.validateCurrentSquadsAt,loadU8,rawLoadU8,configRun,
    SourceSquadsInitialization.action]
end VaultV1.Proofs.SourceCreationModelAfterPreflight
namespace VaultV1.Proofs.SourceCreationModelAfterPreflight
theorem after_config_error (s t : SvmState)
    (buffer vault custody multisig keyA keyB keyC system instructions ix programId error : Ptr)
    (run : SourceCreationPreflight.action buffer vault custody keyA keyB keyC system instructions programId s = .ok () t)
    (configRun : Squads.validateCurrentConfiguration multisig (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) t = .err error t) :
    SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId s =
      .err error t := by
  rw [SourceCreationPreflight.decomposition]
  simp only [Bind.bind,SolanaM.bind,run,SourceCreationFunding.afterFunding,
    Squads.validateCurrentSquadsAt,loadU8,rawLoadU8,configRun]
end VaultV1.Proofs.SourceCreationModelAfterPreflight
namespace VaultV1.Proofs.SourceCreationModelAfterPreflight
theorem after_preflight_error (s t : SvmState)
    (buffer vault custody multisig keyA keyB keyC system instructions ix programId error : Ptr)
    (run : SourceCreationPreflight.action buffer vault custody keyA keyB keyC system instructions programId s = .err error t) :
    SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId s =
      .err error t := by
  rw [SourceCreationPreflight.decomposition]
  simp only [Bind.bind,SolanaM.bind,run]
end VaultV1.Proofs.SourceCreationModelAfterPreflight
