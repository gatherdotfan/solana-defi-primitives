import LeanSVM.Input
import LeanSVM.Runtime

open LeanSVM

namespace VaultV1.Squads

/-!
Current-state Squads V4 eligibility, pinned to the production program ID and
the account schema at Squads-Protocol/v4 revision
3a39735d0c56249bf2ce4b16b3229d7be87ad55f.

This module reads account state and writes only temporary stack memory for PDA
syscalls. It accepts existing multisigs; it imposes no freshness restriction.
It does NOT establish absence of separate spending-limit accounts or previously
approved transactions. Those facts are not encoded in the multisig's current
membership/threshold fields, and transaction_index = 0 would not establish them.

The caller supplies key pointers in Squads' stored member order (ascending public
key order in the authentic account). The caller must separately require all three
creation signatures and establish the whitepaper's ordinary-key requirement.
-/

/-- Anchor discriminator for `Multisig`, interpreted little endian. -/
def multisigDiscriminator : UInt64 := 0xec4fa144ba7974e0

/-- Production ID `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`,
encoded as four little-endian words. There is no caller-selected program ID. -/
@[inline] def requireProgramOwner (owner : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 owner 0) == 0x6823e247cec48106) Err.illegalOwner
  SolanaM.require ((← loadU64 owner 8) == 0x09af87c85e55b1b8) Err.illegalOwner
  SolanaM.require ((← loadU64 owner 16) == 0xf5a36cb6fb7efc2e) Err.illegalOwner
  SolanaM.require ((← loadU64 owner 24) == 0xa8b79cacd468bf2f) Err.illegalOwner

@[inline] def requireZeroKey (key : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 key 0) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU64 key 8) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU64 key 16) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU64 key 24) == 0) Err.invalidAccountData

/-- A member must vote, and the mask may contain only the three known bits.
Every member pair must collectively contain Initiate and Execute permissions. -/
@[inline] def requireVotingMember (mask : UInt8) : SolanaM Unit := do
  SolanaM.require (mask < 8) Err.invalidAccountData
  SolanaM.require ((mask &&& 2) != 0) Err.invalidAccountData

/-- Return the stored bump's offset after validating all serialized member data.
The Borsh optional rent collector changes field offsets. Extra allocated account
space is allowed: Squads' reallocations do not necessarily shrink accounts.
All data reads are dominated by their corresponding length checks. -/
@[inline] def validateCurrentConfiguration
    (multisig : AccountView) (keyA keyB keyC : Ptr) : SolanaM UInt64 := do
  requireNonDup multisig
  requireProgramOwner (AccountView.ownerPtr multisig)
  SolanaM.require (!(← AccountView.isExecutable multisig)) Err.invalidAccountData
  let length ← AccountView.dataLen multisig
  SolanaM.require (length >= 100) Err.invalidAccountData
  let data := AccountView.dataPtr multisig
  SolanaM.require ((← loadU64 data 0) == multisigDiscriminator) Err.invalidAccountData
  requireZeroKey (data + 40)
  SolanaM.require ((← loadU16 data 72) == 2) Err.invalidAccountData
  let collectorTag ← loadU8 data 94
  SolanaM.require (collectorTag <= 1) Err.invalidAccountData
  let bumpOff : UInt64 := if collectorTag == 0 then 95 else 127
  let membersOff := bumpOff + 5
  SolanaM.require (length >= membersOff + 99) Err.invalidAccountData
  SolanaM.require ((← loadU32 data (bumpOff + 1)) == 3) Err.invalidAccountData
  let memberA := data + membersOff
  let memberB := memberA + 33
  let memberC := memberA + 66
  requireKeyNe keyA keyB
  requireKeyNe keyA keyC
  requireKeyNe keyB keyC
  requireKeyEq memberA keyA Err.invalidAccountData
  requireKeyEq memberB keyB Err.invalidAccountData
  requireKeyEq memberC keyC Err.invalidAccountData
  let permissionsA ← loadU8 memberA 32
  let permissionsB ← loadU8 memberB 32
  let permissionsC ← loadU8 memberC 32
  requireVotingMember permissionsA
  requireVotingMember permissionsB
  requireVotingMember permissionsC
  -- Every two-member coalition can initiate, vote and execute. Checking only
  -- the union of all three masks would admit a privileged single member.
  SolanaM.require ((permissionsA ||| permissionsB) == 7) Err.invalidAccountData
  SolanaM.require ((permissionsA ||| permissionsC) == 7) Err.invalidAccountData
  SolanaM.require ((permissionsB ||| permissionsC) == 7) Err.invalidAccountData
  return bumpOff

/-- Verify canonical multisig and custody addresses under the pinned production
Squads program, including the multisig's stored bump. `bumpOff` is an internal
result of `validateCurrentConfiguration`, not an instruction argument.
The chosen custody index identifies the Squads sub-account; it is not a second
Vault identity or an alternate withdrawal destination. -/
@[inline] def validateAddressesAt (buf : Ptr)
    (multisig custody : AccountView) (custodyIndex : UInt8) (bumpOff : UInt64) : SolanaM Unit := do
  requireNonDup custody
  let program := buf
  let seedPrefix := buf + 32
  let vaultLabel := buf + 40
  let index := buf + 48
  let bump := buf + 49
  let seeds := buf + 56
  let derived := buf + 120
  storeU64 program 0 0x6823e247cec48106
  storeU64 program 8 0x09af87c85e55b1b8
  storeU64 program 16 0xf5a36cb6fb7efc2e
  storeU64 program 24 0xa8b79cacd468bf2f
  storeU64 seedPrefix 0 0x67697369746c756d
  storeU64 vaultLabel 0 0x000000746c756176
  storeU8 index 0 custodyIndex
  -- Multisig: ["multisig", "multisig", create_key].
  storeU64 seeds 0 seedPrefix
  storeU64 seeds 8 8
  storeU64 seeds 16 seedPrefix
  storeU64 seeds 24 8
  storeU64 seeds 32 (AccountView.dataPtr multisig + 8)
  storeU64 seeds 40 32
  let multisigRc ← tryFindProgramAddress seeds 3 program derived bump
  SolanaM.require (multisigRc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr multisig) derived Err.invalidSeeds
  SolanaM.require
    ((← loadU8 (AccountView.dataPtr multisig) bumpOff) == (← loadU8 bump)) Err.invalidSeeds
  -- Custody: ["multisig", multisig_address, "vault", custody_index_u8].
  storeU64 seeds 16 (AccountView.keyPtr multisig)
  storeU64 seeds 24 32
  storeU64 seeds 32 vaultLabel
  storeU64 seeds 40 5
  storeU64 seeds 48 index
  storeU64 seeds 56 1
  let custodyRc ← tryFindProgramAddress seeds 4 program derived bump
  SolanaM.require (custodyRc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr custody) derived Err.invalidSeeds

/-- Standalone address validator with the same authoritative body. -/
@[noinline] def validateAddresses
    (multisig custody : AccountView) (custodyIndex : UInt8) (bumpOff : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 160
  validateAddressesAt buf multisig custody custodyIndex bumpOff

/-- Current policy and addresses using the caller's disjoint160-byte region. -/
@[inline] def validateCurrentSquadsAt (buf : Ptr)
    (multisig custody : AccountView) (keyA keyB keyC : Ptr) (custodyIndex : UInt8) : SolanaM Unit := do
  let bumpOff ← validateCurrentConfiguration multisig keyA keyB keyC
  validateAddressesAt buf multisig custody custodyIndex bumpOff

/-- Validate the current eligible Squads configuration and canonical recipient.
The registered keys must be supplied in the multisig's stored order. This function
does not validate their signatures, key curve status, spending-limit absence,
transaction history, or the deployed Squads binary's immutability. -/
@[inline] def validateCurrentSquads
    (multisig custody : AccountView) (keyA keyB keyC : Ptr) (custodyIndex : UInt8) : SolanaM Unit := do
  let bumpOff ← validateCurrentConfiguration multisig keyA keyB keyC
  validateAddresses multisig custody custodyIndex bumpOff

end VaultV1.Squads
