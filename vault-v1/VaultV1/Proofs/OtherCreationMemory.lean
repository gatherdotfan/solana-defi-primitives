import VaultV1.Proofs.CreateCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.OtherCreationMemory

/-- Current Squads validation writes only its fixed workspace. This frame does
not require successful canonical identities as premises or external-span
geometry: both real PDA outputs are known to be 32 bytes. -/
theorem squads_scratch_frame {s t : SvmState} {buf multisig custody a b c : Ptr} {index : UInt8}
    (bound : buf.toNat + 160 < 2 ^ 64)
    (run : VaultV1.Squads.validateCurrentSquadsAt buf multisig custody a b c index s = .ok () t)
    (x : Ptr) (outside : ¬ inSpan buf 160 x) : t.mem x = s.mem x := by
  obtain ⟨off, _, addresses⟩ := (SquadsAddresses.currentAt_ok_iff ..).mp run
  obtain ⟨_, first, call, _, _, call2, _⟩ := (SquadsAddresses.addressesAt_ok_iff ..).mp addresses
  obtain ⟨_, digest, bump, _, found, result⟩ := Create.pda_success_witness call
  obtain ⟨_, digest2, bump2, _, found2, result2⟩ := Create.pda_success_witness call2
  have len := (tryFindPda_some_spec _ _ found).2.2.2.1
  have len2 := (tryFindPda_some_spec _ _ found2).2.2.2.1
  change first = SquadsAddresses.pdaOutput (SquadsAddresses.prepared s buf multisig index) buf digest bump at result
  change t = SquadsAddresses.pdaOutput (SquadsAddresses.custodyPrepared first buf multisig) buf digest2 bump2 at result2
  rw [result2, SquadsAddresses.pda_output_scratch_frame _ _ _ _ _ bound len2 outside,
    SquadsAddresses.custody_prepared_frame _ _ _ _ bound outside, result,
    SquadsAddresses.pda_output_scratch_frame _ _ _ _ _ bound len outside,
    SquadsAddresses.prepared_frame _ _ _ _ _ bound outside]

/-- Any successful creation has an exact account write footprint: the first
Vault's owner, length and 144 data bytes. This uses actual native System CPI
semantics and scratch framing, independent of successful-input eligibility. -/
theorem create_frame {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig a b c system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, a, b, c, system, instructions, ix, pid) s)
    (bound : buffer.toNat + 448 < 2 ^ 64)
    (nonzero : buffer ≠ 0) (stack : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0)
    (native : s.cpiHandler = defaultCpiHandler)
    (geometry : Create.InitGeometry (buffer + initWorkspaceOff) vault system)
    (run : createVaultAt buffer input s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan buffer 448 x)
    (outsideOwner : ¬ inSpan (AccountView.ownerPtr vault) 32 x)
    (outsideLength : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr vault) 144 x) : t.mem x = s.mem x := by
  obtain ⟨v, r, m, aa, bb, cc, sy, ins, ix', pid', reserve, rented, ready,
    parsed', rentRun, _, _, squadsRun, initRun⟩ := Create.create_stages run
  rw [parsed] at parsed'
  cases parsed'
  have rentState := vaultReserveAt_state nonzero stack aligned rentRun
  have rentMeta := vaultReserveAt_metadata nonzero stack aligned rentRun
  have squadsMeta := SquadsAddresses.currentAt_metadata squadsRun
  have handler : ready.cpiHandler = defaultCpiHandler := squadsMeta.2.1.trans (rentMeta.2.1.trans native)
  have n24 : (buffer + squadsWorkspaceOff).toNat = buffer.toNat + 24 :=
    u64_add_toNat_noWrap (by change buffer.toNat + 24 < 2 ^ 64; omega)
  have small : ¬ inSpan (buffer + squadsWorkspaceOff) 160 x := by
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 448) at outsideScratch
    change ¬ ((buffer + squadsWorkspaceOff).toNat ≤ x.toNat ∧ x.toNat < (buffer + squadsWorkspaceOff).toNat + 160)
    rw [n24]; omega
  have first := Create.initialize_frame handler geometry initRun x
    (Create.workspace_outside_init bound outsideScratch) outsideOwner outsideLength outsideData
  have second := squads_scratch_frame (by rw [n24]; omega) squadsRun x small
  rw [first, second, rentState]
  apply SvmState.writeBytes_mem_outside
  · rw [RentSysvar.toBytes_length]; omega
  · rw [RentSysvar.toBytes_length]
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 448) at outsideScratch
    omega

end VaultV1.Proofs.OtherCreationMemory
