import VaultV1.Proofs.Squads

open LeanSVM LeanSVM.Verify
open VaultV1.Squads
namespace VaultV1.Proofs.SourceSquadsModel

local instance (s : SvmState) (p : Ptr) : Decidable (Squads.ZeroKey s p) := by
  unfold Squads.ZeroKey
  infer_instance

/-! Read-only factorization of the actual current Squads configuration validator.
The equations preserve first-error ordering; no eligible configuration, helper
success, or post-state equality is assumed. These are source semantics, not Mono
branch execution proofs or claims about external Squads transaction history. -/

def owner (address : Ptr) : SolanaM Unit := requireProgramOwner address

/-- The four production-program words are checked in their actual order. -/
theorem owner_run (s : SvmState) (address : Ptr) :
    owner address s =
      if s.readU64 address = 0x6823e247cec48106 then
        if s.readU64 (address + 8) = 0x09af87c85e55b1b8 then
          if s.readU64 (address + 16) = 0xf5a36cb6fb7efc2e then
            if s.readU64 (address + 24) = 0xa8b79cacd468bf2f then .ok () s
            else .err Err.illegalOwner s
          else .err Err.illegalOwner s
        else .err Err.illegalOwner s
      else .err Err.illegalOwner s := by
  simp only [owner,requireProgramOwner,loadU64,rawLoadU64,UInt64.add_zero,
    Bind.bind,SolanaM.bind,SolanaM.require,beq_iff_eq]
  by_cases a : s.readU64 address = 0x6823e247cec48106 <;> simp [a,SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU64 (address + 8) = 0x09af87c85e55b1b8 <;> simp [b,SolanaM.pure,SolanaM.fail]
  by_cases c : s.readU64 (address + 16) = 0xf5a36cb6fb7efc2e <;> simp [c,SolanaM.pure,SolanaM.fail]
  by_cases d : s.readU64 (address + 24) = 0xa8b79cacd468bf2f <;> simp [d,SolanaM.pure,SolanaM.fail]

/-- All four zero-key words have the same rejection code and leave state intact. -/
theorem zero_run (s : SvmState) (address : Ptr) :
    requireZeroKey address s =
      if Squads.ZeroKey s address then .ok () s else .err Err.invalidAccountData s := by
  simp only [requireZeroKey,Squads.ZeroKey,loadU64,rawLoadU64,Bind.bind,
    SolanaM.bind,SolanaM.require,beq_iff_eq]
  by_cases a : s.readU64 address = 0 <;> simp [a,SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU64 (address + 8) = 0 <;> simp [b,SolanaM.pure,SolanaM.fail]
  by_cases c : s.readU64 (address + 16) = 0 <;> simp [c,SolanaM.pure,SolanaM.fail]
  by_cases d : s.readU64 (address + 24) = 0 <;> simp [d,SolanaM.pure,SolanaM.fail]

/-- Header checks return the actual loaded size and selected Borsh bump offset. -/
def header (multisig : AccountView) : SolanaM (UInt64 × UInt64) := do
  SolanaM.require (!(← AccountView.isExecutable multisig)) Err.invalidAccountData
  let length ← AccountView.dataLen multisig
  SolanaM.require (length >= 100) Err.invalidAccountData
  let data := AccountView.dataPtr multisig
  SolanaM.require ((← loadU64 data 0) == multisigDiscriminator) Err.invalidAccountData
  requireZeroKey (data + 40)
  SolanaM.require ((← loadU16 data 72) == 2) Err.invalidAccountData
  let collectorTag ← loadU8 data 94
  SolanaM.require (collectorTag <= 1) Err.invalidAccountData
  pure (length, if collectorTag == 0 then 95 else 127)

/-- Actual header failure order, with the optional collector tag selecting offsets. -/
theorem header_run (s : SvmState) (multisig : Ptr) :
    header multisig s =
      if s.readU8 (multisig + 3) ≠ 0 then .err Err.invalidAccountData s
      else if ¬ s.readU64 (multisig + 80) >= 100 then .err Err.invalidAccountData s
      else if s.readU64 (AccountView.dataPtr multisig) ≠ multisigDiscriminator then .err Err.invalidAccountData s
      else if ¬ Squads.ZeroKey s (AccountView.dataPtr multisig + 40) then .err Err.invalidAccountData s
      else if s.readU16 (AccountView.dataPtr multisig + 72) ≠ 2 then .err Err.invalidAccountData s
      else if ¬ s.readU8 (AccountView.dataPtr multisig + 94) <= 1 then .err Err.invalidAccountData s
      else .ok (s.readU64 (multisig + 80),Squads.bumpOffset s multisig) s := by
  simp only [header,AccountView.isExecutable,AccountView.dataLen,ABI.accIsExecutableOffset,
    ABI.accDataLenOffset,rawLoadU8,rawLoadU64,loadU8,loadU16,loadU64,rawLoadU16,
    Bind.bind,Pure.pure,SolanaM.bind,SolanaM.pure,SolanaM.require,UInt64.add_zero,zero_run]
  by_cases a : s.readU8 (multisig + 3) = 0 <;> simp [a,SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU64 (multisig + 80) >= 100 <;> simp [b,SolanaM.pure,SolanaM.fail]
  by_cases c : s.readU64 (AccountView.dataPtr multisig) = multisigDiscriminator <;> simp [c,SolanaM.pure,SolanaM.fail]
  by_cases d : Squads.ZeroKey s (AccountView.dataPtr multisig + 40) <;> simp [d]
  by_cases e : s.readU16 (AccountView.dataPtr multisig + 72) = 2 <;> simp [e,SolanaM.pure,SolanaM.fail]
  by_cases f : s.readU8 (AccountView.dataPtr multisig + 94) <= 1 <;> simp [f,SolanaM.pure,SolanaM.fail,Squads.bumpOffset]
  have nb : ¬ s.readU64 (multisig + 80) < 100 := by
    intro bad
    exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp b) (UInt64.lt_iff_toNat_lt.mp bad)
  have nf : ¬ 1 < s.readU8 (AccountView.dataPtr multisig + 94) := by
    intro bad
    exact Nat.not_lt_of_ge (UInt8.le_iff_toNat_le.mp f) (UInt8.lt_iff_toNat_lt.mp bad)
  simp [nb,nf]

/-- Actual length/count/key checks, with the already loaded length passed in. -/
def members (data : Ptr) (length bump : UInt64) (keyA keyB keyC : Ptr) : SolanaM Unit := do
  let start := bump + 5
  SolanaM.require (length >= start + 99) Err.invalidAccountData
  SolanaM.require ((← loadU32 data (bump + 1)) == 3) Err.invalidAccountData
  let first := data + start
  requireKeyNe keyA keyB
  requireKeyNe keyA keyC
  requireKeyNe keyB keyC
  requireKeyEq first keyA Err.invalidAccountData
  requireKeyEq (first + 33) keyB Err.invalidAccountData
  requireKeyEq (first + 66) keyC Err.invalidAccountData

private theorem key_run (s : SvmState) (left right : Ptr) :
    pubkeyEq left right s = .ok (decide (readPubkey s left = readPubkey s right)) s :=
  (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩

/-- Count and six actual key guards, including all key-distinctness rejections. -/
theorem members_run (s : SvmState) (data : Ptr) (length bump : UInt64) (keyA keyB keyC : Ptr) :
    members data length bump keyA keyB keyC s =
      if ¬ length >= bump + 5 + 99 then .err Err.invalidAccountData s
      else if s.readU32 (data + (bump + 1)) ≠ 3 then .err Err.invalidAccountData s
      else if readPubkey s keyA = readPubkey s keyB then .err Err.invalidAccountData s
      else if readPubkey s keyA = readPubkey s keyC then .err Err.invalidAccountData s
      else if readPubkey s keyB = readPubkey s keyC then .err Err.invalidAccountData s
      else if readPubkey s (data + (bump + 5)) ≠ readPubkey s keyA then .err Err.invalidAccountData s
      else if readPubkey s (data + (bump + 5) + 33) ≠ readPubkey s keyB then .err Err.invalidAccountData s
      else if readPubkey s (data + (bump + 5) + 66) ≠ readPubkey s keyC then .err Err.invalidAccountData s
      else .ok () s := by
  simp only [members,loadU32,rawLoadU32,requireKeyNe,requireKeyEq,Bind.bind,
    SolanaM.bind,SolanaM.require,key_run]
  by_cases a : length >= bump + 5 + 99 <;> simp [a,SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU32 (data + (bump + 1)) = 3 <;> simp [b,SolanaM.pure,SolanaM.fail]
  by_cases c : readPubkey s keyA = readPubkey s keyB <;> simp [c,SolanaM.pure,SolanaM.fail]
  by_cases d : readPubkey s keyA = readPubkey s keyC <;> simp [d,SolanaM.pure,SolanaM.fail]
  by_cases e : readPubkey s keyB = readPubkey s keyC <;> simp [e,SolanaM.pure,SolanaM.fail]
  by_cases f : readPubkey s (data + (bump + 5)) = readPubkey s keyA <;> simp [f,SolanaM.pure,SolanaM.fail]
  by_cases g : readPubkey s (data + (bump + 5) + 33) = readPubkey s keyB <;> simp [g,SolanaM.pure,SolanaM.fail]
  by_cases h : readPubkey s (data + (bump + 5) + 66) = readPubkey s keyC <;> simp [h,SolanaM.pure,SolanaM.fail]

/-- Last stage reads all three masks before the first mask guard, as the source does. -/
def permissions (first : Ptr) : SolanaM Unit := do
  let a ← loadU8 first 32
  let b ← loadU8 (first + 33) 32
  let c ← loadU8 (first + 66) 32
  requireVotingMember a
  requireVotingMember b
  requireVotingMember c
  SolanaM.require ((a ||| b) == 7) Err.invalidAccountData
  SolanaM.require ((a ||| c) == 7) Err.invalidAccountData
  SolanaM.require ((b ||| c) == 7) Err.invalidAccountData

/-- Exact order of all six individual permission guards and all three pair guards. -/
theorem permissions_run (s : SvmState) (first : Ptr) :
    permissions first s =
      let a := s.readU8 (first + 32)
      let b := s.readU8 (first + 33 + 32)
      let c := s.readU8 (first + 66 + 32)
      if ¬ a < 8 then .err Err.invalidAccountData s
      else if a &&& 2 = 0 then .err Err.invalidAccountData s
      else if ¬ b < 8 then .err Err.invalidAccountData s
      else if b &&& 2 = 0 then .err Err.invalidAccountData s
      else if ¬ c < 8 then .err Err.invalidAccountData s
      else if c &&& 2 = 0 then .err Err.invalidAccountData s
      else if a ||| b ≠ 7 then .err Err.invalidAccountData s
      else if a ||| c ≠ 7 then .err Err.invalidAccountData s
      else if b ||| c ≠ 7 then .err Err.invalidAccountData s
      else .ok () s := by
  simp only [permissions,requireVotingMember,loadU8,rawLoadU8,Bind.bind,
    SolanaM.bind,SolanaM.require]
  by_cases a : s.readU8 (first + 32) < 8 <;> simp [a,SolanaM.pure,SolanaM.fail]
  by_cases b : s.readU8 (first + 32) &&& 2 = 0 <;> simp [b,SolanaM.pure,SolanaM.fail]
  by_cases c : s.readU8 (first + 33 + 32) < 8 <;> simp [c,SolanaM.pure,SolanaM.fail]
  by_cases d : s.readU8 (first + 33 + 32) &&& 2 = 0 <;> simp [d,SolanaM.pure,SolanaM.fail]
  by_cases e : s.readU8 (first + 66 + 32) < 8 <;> simp [e,SolanaM.pure,SolanaM.fail]
  by_cases f : s.readU8 (first + 66 + 32) &&& 2 = 0 <;> simp [f,SolanaM.pure,SolanaM.fail]
  by_cases g : s.readU8 (first + 32) ||| s.readU8 (first + 33 + 32) = 7 <;> simp [g,SolanaM.pure,SolanaM.fail]
  by_cases h : s.readU8 (first + 32) ||| s.readU8 (first + 66 + 32) = 7 <;> simp [h,SolanaM.pure,SolanaM.fail]
  by_cases i : s.readU8 (first + 33 + 32) ||| s.readU8 (first + 66 + 32) = 7 <;> simp [i,SolanaM.pure,SolanaM.fail]
  have nc : ¬ 8 ≤ s.readU8 (first + 33 + 32) := by
    intro bad
    exact Nat.not_lt_of_ge (UInt8.le_iff_toNat_le.mp bad) (UInt8.lt_iff_toNat_lt.mp c)
  have ne : ¬ 8 ≤ s.readU8 (first + 66 + 32) := by
    intro bad
    exact Nat.not_lt_of_ge (UInt8.le_iff_toNat_le.mp bad) (UInt8.lt_iff_toNat_lt.mp e)
  simp [nc,ne]

/-- Read-only current configuration factored at each source guard group. -/
def configuration (multisig : AccountView) (keyA keyB keyC : Ptr) : SolanaM UInt64 := do
  requireNonDup multisig
  owner (AccountView.ownerPtr multisig)
  let (length,bump) ← header multisig
  members (AccountView.dataPtr multisig) length bump keyA keyB keyC
  permissions (AccountView.dataPtr multisig + (bump + 5))
  pure bump

/-- This is an equation for the actual validator, not a second unconnected model. -/
theorem configuration_decomposition (multisig : AccountView) (keyA keyB keyC : Ptr) :
    validateCurrentConfiguration multisig keyA keyB keyC = configuration multisig keyA keyB keyC := by
  simp only [validateCurrentConfiguration,configuration,owner,header,members,permissions,
    bind_assoc,pure_bind]

/-- State preservation for a computed step, including rejection. -/
def Unchanged {α : Type} (s : SvmState) (result : SvmStep α) : Prop :=
  match result with
  | .ok _ t => t = s
  | .err _ t => t = s

theorem owner_unchanged (s : SvmState) (address : Ptr) : Unchanged s (owner address s) := by
  rw [owner_run]
  repeat' first | split | rfl

theorem header_unchanged (s : SvmState) (multisig : Ptr) : Unchanged s (header multisig s) := by
  rw [header_run]
  repeat' first | split | rfl

theorem members_unchanged (s : SvmState) (data : Ptr) (length bump : UInt64) (keyA keyB keyC : Ptr) :
    Unchanged s (members data length bump keyA keyB keyC s) := by
  rw [members_run]
  repeat' first | split | rfl

theorem permissions_unchanged (s : SvmState) (first : Ptr) : Unchanged s (permissions first s) := by
  rw [permissions_run]
  dsimp only
  repeat' first | split | rfl

/-- Ordered all-outcome factorization of the real configuration check. Every
stage is evaluated at the unchanged original state; the first failing stage's
exact error is propagated. Each stage's equation exposes its individual guards. -/
theorem configuration_run (s : SvmState) (multisig : Ptr) (keyA keyB keyC : Ptr) :
    validateCurrentConfiguration multisig keyA keyB keyC s =
      if s.mem multisig = ABI.nonDupMarker then
        match owner (AccountView.ownerPtr multisig) s with
        | .err code _ => .err code s
        | .ok _ _ => match header multisig s with
          | .err code _ => .err code s
          | .ok (length,bump) _ =>
            match members (AccountView.dataPtr multisig) length bump keyA keyB keyC s with
            | .err code _ => .err code s
            | .ok _ _ => match permissions (AccountView.dataPtr multisig + (bump + 5)) s with
              | .err code _ => .err code s
              | .ok _ _ => .ok bump s
      else .err Err.invalidAccountData s := by
  rw [configuration_decomposition]
  simp only [configuration,requireNonDup,AccountView.requireNonDup,rawLoadU8,
    Bind.bind,SolanaM.bind,SolanaM.require,SvmState.readU8,beq_iff_eq]
  by_cases marker : s.mem multisig = ABI.nonDupMarker
  · simp only [marker,ite_true,SolanaM.pure]
    have ownerSame := owner_unchanged s (AccountView.ownerPtr multisig)
    cases ho : owner (AccountView.ownerPtr multisig) s with
    | err code u => simp only [ho,Unchanged] at ownerSame; subst u; rfl
    | ok value u =>
      simp only [ho,Unchanged] at ownerSame
      subst u
      dsimp only
      have headerSame := header_unchanged s multisig
      cases hh : header multisig s with
      | err code u => simp only [hh,Unchanged] at headerSame; subst u; rfl
      | ok pair u =>
        simp only [hh,Unchanged] at headerSame
        subst u
        rcases pair with ⟨length,bump⟩
        dsimp only
        have membersSame := members_unchanged s (AccountView.dataPtr multisig) length bump keyA keyB keyC
        cases hm : members (AccountView.dataPtr multisig) length bump keyA keyB keyC s with
        | err code u => simp only [hm,Unchanged] at membersSame; subst u; rfl
        | ok value u =>
          simp only [hm,Unchanged] at membersSame
          subst u
          dsimp only
          have permissionsSame := permissions_unchanged s (AccountView.dataPtr multisig + (bump + 5))
          cases hp : permissions (AccountView.dataPtr multisig + (bump + 5)) s with
          | err code u => simp only [hp,Unchanged] at permissionsSame; subst u; rfl
          | ok value u => simp only [hp,Unchanged] at permissionsSame; subst u; rfl
  · simp only [marker,ite_false,SolanaM.fail]

/-- Entire state equality holds for all success and error results, not just for
eligible configurations. -/
theorem configuration_unchanged (s : SvmState) (multisig : Ptr) (keyA keyB keyC : Ptr) :
    Unchanged s (validateCurrentConfiguration multisig keyA keyB keyC s) := by
  rw [configuration_run]
  repeat' first | split | rfl

end VaultV1.Proofs.SourceSquadsModel
