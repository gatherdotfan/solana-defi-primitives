import VaultV1.Proofs.SourceInitializationPda
open LeanSVM LeanSVM.Verify
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationModel

/-- The authoritative source continuation once the canonical signing descriptors
are prepared; native failures retain their actual source results. -/
def afterSigned (buf vault recipient keyA keyB keyC system programId : Ptr) : SolanaM Unit := do
  allocateVault system vault (buf + 8) (buf + 96)
  let rc ← SourceInitializationTail.assignRaw system vault programId (buf + 8) (buf + 96)
  SourceInitializationTail.finish vault recipient keyA keyB keyC programId (buf + 88) rc

/-- Exact source decomposition at the first native syscall and both canonical-PDA
guards. The real function is evaluated; neither success nor desired state is assumed. -/
theorem run_eq (s : SvmState) (buf vault recipient keyA keyB keyC system programId : Ptr) :
    initializeVaultAt buf vault recipient keyA keyB keyC system programId s =
      match sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
          (Create.seedState buf s recipient) with
      | .err code t => .err code t
      | .ok rc t =>
        if rc = 0 then
          if readPubkey t (AccountView.keyPtr vault) = readPubkey t (buf + 56) then
            afterSigned buf vault recipient keyA keyB keyC system programId
              (Create.signedSeedState t buf)
          else .err Err.invalidSeeds t
        else .err Err.invalidSeeds t := by
  rw [SourceInitializationTail.initialize_decomposition]
  simp only [SourceInitializationTail.initializePrefix, Bind.bind, SolanaM.bind,
    storeU64, rawStoreU64, tryFindProgramAddress]
  cases call : sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
      (Create.seedState buf s recipient) with
  | err code t =>
    have expanded := call
    unfold Create.seedState at expanded
    rw [expanded]
  | ok rc t =>
    have expanded := call
    unfold Create.seedState at expanded
    rw [expanded]
    have keys : pubkeyEq (AccountView.keyPtr vault) (buf + 56) t =
        .ok (decide (readPubkey t (AccountView.keyPtr vault) = readPubkey t (buf + 56))) t :=
      (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩
    by_cases zero : rc = 0
    all_goals by_cases canonical : readPubkey t (AccountView.keyPtr vault) = readPubkey t (buf + 56)
    all_goals simp [zero, canonical, SolanaM.require, SolanaM.pure, SolanaM.fail,
      requireKeyEq, keys, Bind.bind, SolanaM.bind, afterSigned, Create.signedSeedState]
    cases allocateVault system vault (buf + 8) (buf + 96)
      ((t.writeU64 (buf + 8 + 32) (buf + 88)).writeU64 (buf + 8 + 40) 1) <;> rfl

end VaultV1.Proofs.SourceInitializationModel
