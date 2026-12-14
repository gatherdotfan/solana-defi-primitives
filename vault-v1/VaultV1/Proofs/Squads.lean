import VaultV1.Squads
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open VaultV1.Squads

namespace VaultV1.Proofs.Squads

/-! These proofs describe the actual read-only current-configuration validator.
They do not certify Squads history, spending-limit absence, ordinary-key status,
creation signatures, deployed dependency immutability, or the compiled artifact.
-/

def PinnedOwner (s : SvmState) (p : Ptr) : Prop :=
  s.readU64 (p + 0) = 0x6823e247cec48106 ∧
  s.readU64 (p + 8) = 0x09af87c85e55b1b8 ∧
  s.readU64 (p + 16) = 0xf5a36cb6fb7efc2e ∧
  s.readU64 (p + 24) = 0xa8b79cacd468bf2f

def ZeroKey (s : SvmState) (p : Ptr) : Prop :=
  s.readU64 (p + 0) = 0 ∧ s.readU64 (p + 8) = 0 ∧
  s.readU64 (p + 16) = 0 ∧ s.readU64 (p + 24) = 0

def VotingMember (mask : UInt8) : Prop := mask < 8 ∧ mask &&& 2 ≠ 0

/-- Each selected two-member coalition contains someone able to initiate and
someone able to execute. The two roles may belong to different members. -/
def PairRoles (a b : UInt8) : Prop :=
  (a &&& 1 ≠ 0 ∨ b &&& 1 ≠ 0) ∧ (a &&& 4 ≠ 0 ∨ b &&& 4 ≠ 0)

def SymmetricPermissions (a b c : UInt8) : Prop :=
  VotingMember a ∧ VotingMember b ∧ VotingMember c ∧
  (a ||| b) = 7 ∧ (a ||| c) = 7 ∧ (b ||| c) = 7

theorem or_bit_nonzero {a b bit : UInt8} (h : (a ||| b) &&& bit ≠ 0) :
    a &&& bit ≠ 0 ∨ b &&& bit ≠ 0 := by
  have distribution : (a ||| b) &&& bit = (a &&& bit) ||| (b &&& bit) := by
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.and_or_distrib_right]
  by_cases ha : a &&& bit = 0
  · right
    intro hb
    apply h
    rw [distribution, ha, hb]
    rfl
  · exact Or.inl ha

theorem pair_union_has_roles {a b : UInt8} (h : (a ||| b) = 7) : PairRoles a b := by
  constructor
  · apply or_bit_nonzero
    rw [h]
    decide
  · apply or_bit_nonzero
    rw [h]
    decide

/-- Permission eligibility entails the required roles for all three possible
two-member coalitions, including the pair that excludes any privileged member. -/
theorem symmetric_permissions_every_pair {a b c : UInt8}
    (eligible : SymmetricPermissions a b c) :
    PairRoles a b ∧ PairRoles a c ∧ PairRoles b c := by
  obtain ⟨_, _, _, hab, hac, hbc⟩ := eligible
  exact ⟨pair_union_has_roles hab, pair_union_has_roles hac, pair_union_has_roles hbc⟩

def AtLeastTwo (p q r : Prop) : Prop := (p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)

theorem pair_coverage_at_least_two {p q r : Prop}
    (ab : p ∨ q) (ac : p ∨ r) (bc : q ∨ r) : AtLeastTwo p q r := by
  rcases ab with hp | hq
  · rcases bc with hq | hr
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inl ⟨hp, hr⟩)
  · rcases ac with hp | hr
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inr ⟨hq, hr⟩)

/-- The pairwise machine checks imply at least two initiators and at least two
executors, not merely one privileged member of each kind somewhere in the set. -/
theorem symmetric_permissions_two_of_each {a b c : UInt8}
    (eligible : SymmetricPermissions a b c) :
    AtLeastTwo (a &&& 1 ≠ 0) (b &&& 1 ≠ 0) (c &&& 1 ≠ 0) ∧
    AtLeastTwo (a &&& 4 ≠ 0) (b &&& 4 ≠ 0) (c &&& 4 ≠ 0) := by
  obtain ⟨ab, ac, bc⟩ := symmetric_permissions_every_pair eligible
  exact ⟨pair_coverage_at_least_two ab.1 ac.1 bc.1,
    pair_coverage_at_least_two ab.2 ac.2 bc.2⟩

/-- Concrete positive permission witnesses; unanimity of all capabilities is
not required, and the initiator/executor roles may be distributed. -/
theorem symmetric_permissions_witnesses :
    SymmetricPermissions 7 7 7 ∧ SymmetricPermissions 3 6 7 ∧
      SymmetricPermissions 7 7 2 := by
  simp only [SymmetricPermissions, VotingMember]
  decide

/-- A sole initiating/executing member is insufficient, as is a sole initiator
or a sole executor. These witnesses exercise the pair that lacks that role. -/
theorem asymmetric_permissions_rejected :
    ¬ SymmetricPermissions 7 2 2 ∧ ¬ SymmetricPermissions 3 6 2 := by
  simp only [SymmetricPermissions, VotingMember]
  decide

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩
    cases u
    exact h
  · intro h
    exact ⟨(), h⟩

theorem program_owner_ok_iff (p : Ptr) (s t : SvmState) :
    requireProgramOwner p s = .ok () t ↔ PinnedOwner s p ∧ t = s := by
  simp [requireProgramOwner, PinnedOwner, bind_ok_iff, loadU64_ok_iff, require_ok_iff,
    and_assoc, and_left_comm, and_comm]
  intro same
  subst t
  simp [eq_comm]

theorem zero_key_ok_iff (p : Ptr) (s t : SvmState) :
    requireZeroKey p s = .ok () t ↔ ZeroKey s p ∧ t = s := by
  simp [requireZeroKey, ZeroKey, bind_ok_iff, loadU64_ok_iff, require_ok_iff,
    and_assoc, and_left_comm, and_comm]
  intro same
  subst t
  simp [eq_comm]

theorem voting_member_ok_iff (mask : UInt8) (s t : SvmState) :
    requireVotingMember mask s = .ok () t ↔ VotingMember mask ∧ t = s := by
  simp [requireVotingMember, VotingMember, bind_ok_iff, require_ok_iff,
    and_assoc, and_left_comm, and_comm]

def bumpOffset (s : SvmState) (multisig : AccountView) : UInt64 :=
  if s.readU8 (AccountView.dataPtr multisig + 94) == 0 then 95 else 127

def memberStart (s : SvmState) (multisig : AccountView) : Ptr :=
  AccountView.dataPtr multisig + (bumpOffset s multisig + 5)

/-- Pure observations of the supplied account bytes. This is a specification,
not an assumed invariant: `configuration_ok_iff` derives every field from the
real validator, and its reverse direction proves successful execution. -/
def ConfigurationFacts (s : SvmState) (multisig : AccountView)
    (keyA keyB keyC : Ptr) (result : UInt64) : Prop :=
  let data := AccountView.dataPtr multisig
  let size := s.readU64 (multisig + ABI.accDataLenOffset)
  let first := memberStart s multisig
  let pa := s.readU8 (first + 32)
  let pb := s.readU8 (first + 33 + 32)
  let pc := s.readU8 (first + 66 + 32)
  s.mem multisig = ABI.nonDupMarker ∧
  PinnedOwner s (AccountView.ownerPtr multisig) ∧
  s.readU8 (multisig + ABI.accIsExecutableOffset) = 0 ∧
  size >= 100 ∧
  s.readU64 (data + 0) = multisigDiscriminator ∧
  ZeroKey s (data + 40) ∧
  s.readU16 (data + 72) = 2 ∧
  s.readU8 (data + 94) <= 1 ∧
  size >= (bumpOffset s multisig + 5) + 99 ∧
  s.readU32 (data + (bumpOffset s multisig + 1)) = 3 ∧
  readPubkey s keyA ≠ readPubkey s keyB ∧
  readPubkey s keyA ≠ readPubkey s keyC ∧
  readPubkey s keyB ≠ readPubkey s keyC ∧
  readPubkey s first = readPubkey s keyA ∧
  readPubkey s (first + 33) = readPubkey s keyB ∧
  readPubkey s (first + 66) = readPubkey s keyC ∧
  VotingMember pa ∧ VotingMember pb ∧ VotingMember pc ∧
  (pa ||| pb) = 7 ∧
  (pa ||| pc) = 7 ∧
  (pb ||| pc) = 7 ∧
  result = bumpOffset s multisig

theorem configuration_ok_iff (multisig : AccountView) (keyA keyB keyC : Ptr)
    (result : UInt64) (s t : SvmState) :
    validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t ↔
      ConfigurationFacts s multisig keyA keyB keyC result ∧ t = s := by
  simp [-bind_pure_comp, validateCurrentConfiguration, ConfigurationFacts, bumpOffset, memberStart,
    bind_ok_iff, requireNonDup_ok_iff, program_owner_ok_iff, zero_key_ok_iff,
    voting_member_ok_iff, AccountView.isExecutable, AccountView.dataLen,
    rawLoadU8_ok_iff, rawLoadU64_ok_iff, loadU8_ok_iff, loadU16_ok_iff,
    loadU32_ok_iff, loadU64_ok_iff, requireKeyEq_ok_iff, requireKeyNe_ok_iff,
    require_ok_iff, and_assoc, unit_exists]

/-- Every successful configuration check preserves all state, including every
account byte, account lamport balance, stack, CPI trace and runtime metadata. -/
theorem configuration_preserves_state
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (run : validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t) : t = s :=
  ((configuration_ok_iff ..).mp run).2

/-- The actual validator establishes all three voters, no unknown permission
bits, and symmetric two-member capability, from the stored account bytes. -/
theorem configuration_symmetric_permissions
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (run : validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t) :
    let first := memberStart s multisig
    SymmetricPermissions (s.readU8 (first + 32)) (s.readU8 (first + 33 + 32))
      (s.readU8 (first + 66 + 32)) := by
  have facts := ((configuration_ok_iff ..).mp run).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, va, vb, vc, ab, ac, bc, _⟩ := facts
  exact ⟨va, vb, vc, ab, ac, bc⟩

theorem configuration_every_pair_roles
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (run : validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t) :
    let first := memberStart s multisig
    let a := s.readU8 (first + 32)
    let b := s.readU8 (first + 33 + 32)
    let c := s.readU8 (first + 66 + 32)
    PairRoles a b ∧ PairRoles a c ∧ PairRoles b c :=
  symmetric_permissions_every_pair (configuration_symmetric_permissions run)

/-- An eligible current account can always pass the configuration-only check.
This is constructive liveness over arbitrary account bytes satisfying the spec,
not a claim about PDA syscalls or historical wallet policy. -/
theorem configuration_succeeds (multisig : AccountView) (keyA keyB keyC : Ptr)
    (result : UInt64) (s : SvmState)
    (facts : ConfigurationFacts s multisig keyA keyB keyC result) :
    validateCurrentConfiguration multisig keyA keyB keyC s = .ok result s :=
  (configuration_ok_iff ..).mpr ⟨facts, rfl⟩

/-- Both optional rent-collector encodings have a statically bounded member
region. The last member's last byte is strictly inside the declared data size.
This proves successful-input relative offsets, not runtime input-pointer geometry. -/
theorem configuration_member_bounds
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (run : validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t) :
    (result = 95 ∨ result = 127) ∧
    result.toNat + 104 <= (s.readU64 (multisig + ABI.accDataLenOffset)).toNat := by
  have facts := ((configuration_ok_iff ..).mp run).1
  rcases facts with ⟨_, _, _, _, _, _, _, _, hLength, _, _, _, _, _, _, _, _, _, _, _, _, _, hResult⟩
  rw [hResult]
  unfold bumpOffset at hLength ⊢
  split
  all_goals simp_all [UInt64.le_iff_toNat_le]

/-- Success checks the authentic program owner, account discriminator, absent
external configuration authority and threshold two in the actual account bytes. -/
theorem configuration_identity_and_policy
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (run : validateCurrentConfiguration multisig keyA keyB keyC s = .ok result t) :
    PinnedOwner s (AccountView.ownerPtr multisig) ∧
    s.readU64 (AccountView.dataPtr multisig) = multisigDiscriminator ∧
    ZeroKey s (AccountView.dataPtr multisig + 40) ∧
    s.readU16 (AccountView.dataPtr multisig + 72) = 2 := by
  have facts := ((configuration_ok_iff ..).mp run).1
  rcases facts with ⟨_, owner, _, _, magic, authority, threshold, _⟩
  exact ⟨owner, by simpa using magic, authority, threshold⟩

/-- A foreign program-owned account cannot pass as a Squads multisig. -/
theorem rejects_foreign_owner
    {multisig : AccountView} {keyA keyB keyC : Ptr} {result : UInt64} {s t : SvmState}
    (foreign : ¬ PinnedOwner s (AccountView.ownerPtr multisig)) :
    validateCurrentConfiguration multisig keyA keyB keyC s ≠ .ok result t := by
  intro run
  exact foreign (configuration_identity_and_policy run).1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "VaultV1.Proofs.Squads.")

end VaultV1.Proofs.Squads
