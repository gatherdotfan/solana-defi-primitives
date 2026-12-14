import VaultV1.Proofs.SourceSquadsPda
import VaultV1.Proofs.SourceInstructionsMetaModel
open LeanSVM LeanSVM.Verify VaultV1
namespace VaultV1.Proofs.SourceSquadsAddressModel

/-- Exact last native-return guards of the real address validator. -/
def custodyChecks (buf custody rc : Ptr) : SolanaM Unit := do
  SolanaM.require (rc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr custody) (buf + 120) Err.invalidSeeds

/-- The suffix after the first native address derivation. -/
def multisigChecks (buf multisig custody bumpOff rc : Ptr) : SolanaM Unit := do
  SolanaM.require (rc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr multisig) (buf + 120) Err.invalidSeeds
  SolanaM.require
    ((← loadU8 (AccountView.dataPtr multisig) bumpOff) == (← loadU8 (buf + 49))) Err.invalidSeeds
  storeU64 (buf + 56) 16 (AccountView.keyPtr multisig)
  storeU64 (buf + 56) 24 32
  storeU64 (buf + 56) 32 (buf + 40)
  storeU64 (buf + 56) 40 5
  storeU64 (buf + 56) 48 (buf + 48)
  storeU64 (buf + 56) 56 1
  let result ← tryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49)
  custodyChecks buf custody result

theorem custody_run (s : SvmState) (buf custody rc : Ptr) :
    custodyChecks buf custody rc s =
      if rc ≠ 0 then .err Err.invalidSeeds s
      else if readPubkey s (custody + 8) ≠ readPubkey s (buf + 120) then
        .err Err.invalidSeeds s else .ok () s := by
  simp only [custodyChecks,Bind.bind,SolanaM.bind,SolanaM.require,beq_iff_eq,
    SourceInstructionsMetaModel.key_run,AccountView.keyPtr,ABI.accKeyOffset]
  by_cases zero : rc = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]

theorem multisig_run (s : SvmState) (buf multisig custody bumpOff rc : Ptr) :
    multisigChecks buf multisig custody bumpOff rc s =
      if rc ≠ 0 then .err Err.invalidSeeds s
      else if readPubkey s (multisig + 8) ≠ readPubkey s (buf + 120) then
        .err Err.invalidSeeds s
      else if s.mem (multisig + 88 + bumpOff) ≠ s.mem (buf + 49) then
        .err Err.invalidSeeds s
      else (do
        let result ← tryFindProgramAddress (buf + 56) 4 buf (buf + 120) (buf + 49)
        custodyChecks buf custody result) (SquadsAddresses.custodyPrepared s buf multisig) := by
  simp only [multisigChecks,Bind.bind,SolanaM.bind,SolanaM.require,beq_iff_eq,
    SourceInstructionsMetaModel.key_run,AccountView.keyPtr,ABI.accKeyOffset,
    AccountView.dataPtr,ABI.accDataOffset,loadU8,rawLoadU8,SvmState.readU8,
    storeU64,rawStoreU64,SquadsAddresses.custodyPrepared,UInt64.add_assoc,UInt64.reduceAdd,
    UInt64.add_zero]
  by_cases zero : rc = 0 <;> simp_all [SolanaM.pure,SolanaM.fail]
  by_cases key : readPubkey s (multisig + 8) = readPubkey s (buf + 120) <;> simp_all
  by_cases bump : s.mem (multisig + (88 + bumpOff)) = s.mem (buf + 49) <;> simp only [bump,↓reduceIte] <;> rfl

theorem addresses_run (s : SvmState) (buf multisig custody bumpOff : Ptr) (index : UInt8) :
    Squads.validateAddressesAt buf multisig custody index bumpOff s =
      if s.mem custody ≠ ABI.nonDupMarker then .err Err.invalidAccountData s
      else (do
        let result ← tryFindProgramAddress (buf + 56) 3 buf (buf + 120) (buf + 49)
        multisigChecks buf multisig custody bumpOff result)
          (SquadsAddresses.prepared s buf multisig index) := by
  simp only [Squads.validateAddressesAt,LeanSVM.requireNonDup,AccountView.requireNonDup,
    loadU8,rawLoadU8,Bind.bind,SolanaM.bind,SolanaM.require,SvmState.readU8,beq_iff_eq]
  by_cases marker : s.mem custody = ABI.nonDupMarker
  · simp only [marker,Ne,not_true_eq_false,↓reduceIte,SolanaM.pure,
      storeU64,rawStoreU64,storeU8,rawStoreU8,SquadsAddresses.prepared,
      multisigChecks,custodyChecks,loadU8,rawLoadU8,Bind.bind,SolanaM.bind,
      SolanaM.require,SvmState.readU8,beq_iff_eq,
      UInt64.add_assoc,UInt64.reduceAdd,UInt64.add_zero]
  · simp only [Ne,marker,not_false_eq_true,↓reduceIte,SolanaM.fail]

end VaultV1.Proofs.SourceSquadsAddressModel
