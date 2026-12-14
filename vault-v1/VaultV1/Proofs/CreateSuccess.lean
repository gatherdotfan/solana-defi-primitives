import VaultV1.Proofs.CreateInitializerSuccess
import VaultV1.Proofs.Dispatch

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Original serialized conditions for the complete creation handler. This
collects the actual whitepaper/configuration checks, runtime geometry and
canonical identities. No parser, validator, CPI or handler success is assumed. -/
structure CreationInputs (buffer input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (multisigBump custodyBump vaultBump : UInt8)
    (originalSigner : Bool) (specs : List SerializedAccSpec) : Prop where
  layout : ValidSerializedInput s input specs 2
  count : specs.length = 8
  markers : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker
  slots : vault = accPtr input specs 0 ∧ recipient = accPtr input specs 1 ∧
    multisig = accPtr input specs 2 ∧ keyA = accPtr input specs 3 ∧ keyB = accPtr input specs 4 ∧
    keyC = accPtr input specs 5 ∧ system = accPtr input specs 6 ∧ instructions = accPtr input specs 7 ∧
    ix = { ptr := afterAccsPtr input specs + 8, len := 2 } ∧ pid = afterAccsPtr input specs + 8 + 2
  preflight : CreationPreflight s input vault recipient keyA keyB keyC system instructions ix pid
  workspace : buffer.toNat + 448 < ACC_MEM_LO.toNat
  nonzero : buffer ≠ 0
  aligned : buffer.toNat % 8 = 0
  accounts : ∀ p, p = vault ∨ p = recipient ∨ p = multisig ∨ p = keyA ∨ p = keyB ∨ p = keyC →
    ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 320 < 2 ^ 64
  ixAbove : ACC_MEM_LO.toNat ≤ ix.ptr.toNat
  ixBound : ix.ptr.toNat + 2 < 2 ^ 64
  supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits
  funded : effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
    (s.readU64 (vault + ABI.accLamportsOffset)).toNat
  configuration : Squads.ConfigurationFacts s multisig (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (Squads.bumpOffset s multisig)
  squadsGeometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
    multisig recipient (Squads.bumpOffset s multisig)
  recipientMarker : s.mem recipient = ABI.nonDupMarker
  multisigPda : tryFindPda
    (SquadsAddresses.namespaceBytes ++ SquadsAddresses.namespaceBytes ++
      s.readBytes (AccountView.dataPtr multisig + 8) 32)
    SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr multisig) 32, multisigBump)
  storedBump : s.readU8 (AccountView.dataPtr multisig + Squads.bumpOffset s multisig) = multisigBump
  custodyPda : tryFindPda
    (SquadsAddresses.namespaceBytes ++ s.readBytes (AccountView.keyPtr multisig) 32 ++
      SquadsAddresses.vaultLabelBytes ++ [s.readU8 (ix.ptr + 1)])
    SquadsAddresses.programBytes = some (s.readBytes (AccountView.keyPtr recipient) 32, custodyBump)
  initializer : InitializerInputs (buffer + initWorkspaceOff) s vault recipient system pid vaultBump originalSigner

/-- Complete constructive creation: real parsing/preflight, rent, current Squads
configuration and address validation, canonical Vault derivation, native System
allocation/assignment and final immutable initialization all execute from the
original inputs. -/
theorem create_from_serialized (buffer input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (multisigBump custodyBump vaultBump : UInt8)
    (originalSigner : Bool) (specs : List SerializedAccSpec)
    (h : CreationInputs buffer input s vault recipient multisig keyA keyB keyC system instructions
      ix pid multisigBump custodyBump vaultBump originalSigner specs) :
    ∃ t, createVaultAt buffer input s = .ok () t := by
  obtain ⟨ready, prefixRun, metadata, frame⟩ := create_prefix_from_serialized buffer input s
    vault recipient multisig keyA keyB keyC system instructions ix pid multisigBump custodyBump
    specs h.layout h.count h.markers h.slots h.preflight h.workspace h.nonzero h.aligned h.accounts
    h.ixAbove h.ixBound h.supported h.funded h.configuration h.squadsGeometry h.recipientMarker
    h.multisigPda h.storedBump h.custodyPda
  have readyInputs := h.initializer.frame metadata (fun x above => frame x (by
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 184)
    have bound := h.workspace
    omega))
  obtain ⟨t, initialized⟩ := initialize_from_initial (buffer + initWorkspaceOff) ready vault recipient
    keyA keyB keyC system pid vaultBump originalSigner readyInputs
  exact ⟨t, prefixRun.trans initialized⟩

/-- Public dispatch reaches the constructed creation handler after its real
448-byte allocation. Conditions are evaluated on that pure stack-cursor update;
all account bytes and runtime metadata are the original input's. -/
theorem public_create_from_serialized (input : Ptr) (s : SvmState)
    (vault recipient multisig keyA keyB keyC system instructions : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (multisigBump custodyBump vaultBump : UInt8)
    (originalSigner : Bool) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2)
    (h : CreationInputs (s.stackSp - workspaceSize) input (Withdrawal.workspaceState s)
      vault recipient multisig keyA keyB keyC system instructions ix pid
      multisigBump custodyBump vaultBump originalSigner specs) :
    ∃ t, entrypoint input s = .ok () t := by
  have ixEq := h.slots.2.2.2.2.2.2.2.2.1
  have opcode : s.readU8 (afterAccsPtr input specs + 8) = 0 := by
    have tag := h.preflight.tag
    rw [ixEq] at tag
    exact tag
  obtain ⟨t, run⟩ := create_from_serialized (s.stackSp - workspaceSize) input (Withdrawal.workspaceState s)
    vault recipient multisig keyA keyB keyC system instructions ix pid multisigBump custodyBump vaultBump
    originalSigner specs h
  refine ⟨t, ?_⟩
  rw [Dispatch.creation layout opcode]
  simpa [createVault, stackAlloc, rawStackAlloc, Bind.bind, SolanaM.bind, workspaceSize,
    Withdrawal.workspaceState, Withdrawal.workspacePointer] using run

end VaultV1.Proofs.Create
