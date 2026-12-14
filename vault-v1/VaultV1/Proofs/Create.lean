import VaultV1.Proofs.CreateComposition
import VaultV1.Proofs.CreateGenesis
import VaultV1.Proofs.CreateAllocateEffects
import VaultV1.Proofs.CreateAssignPayload
import VaultV1.Proofs.CreateConstruction
import VaultV1.Proofs.CreateSuccess
import VaultV1.Proofs.CreatePostconditions
import VaultV1.Proofs.CreateBump
import VaultV1.Proofs.CreateSerializedGeometry
import VaultV1.Proofs.TransactionSigners

open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify

namespace VaultV1.Proofs.Create

/-! Actual creation entry checks; initializer and CPI adapters are proved in
the imported modules. Constructive creation from original serialized inputs is
included; concrete input inhabitation and persistent genesis readback are
provided by companion witness and commit modules. -/

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩
    cases u
    exact h
  · intro h
    exact ⟨(), h⟩

private theorem executable_run (account : AccountView) (s : SvmState) :
    AccountView.isExecutable account s =
      .ok (s.readU8 (account + ABI.accIsExecutableOffset) != 0) s := rfl

/-- Successful creation encounters an empty System-owned vault in the original
input state, before rent scratch, Squads derivation, or any CPI can execute. -/
theorem requires_empty {buffer input : Ptr} {s t : SvmState}
    (run : createVaultAt buffer input s = .ok () t) :
    ∃ vault recipient multisig keyA keyB keyC system instructions ix programId,
      Input.parseStrict8 input Err.invalidAccountData s =
        .ok (vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId) s ∧
      s.readU64 (vault + ABI.accDataLenOffset) = 0 ∧
      readPubkey s (AccountView.ownerPtr vault) = readPubkey s (AccountView.keyPtr system) ∧
      s.readU64 (AccountView.keyPtr system + 0) = 0 ∧
      s.readU64 (AccountView.keyPtr system + 8) = 0 ∧
      s.readU64 (AccountView.keyPtr system + 16) = 0 ∧
      s.readU64 (AccountView.keyPtr system + 24) = 0 := by
  unfold createVaultAt at run
  obtain ⟨count, s1, countRun, tail1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp countRun
  obtain ⟨_, s2, checkCount, tail2⟩ := (bind_ok_iff ..).mp tail1
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp checkCount
  obtain ⟨⟨vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId⟩,
    s3, parsed, tail3⟩ := (bind_ok_iff ..).mp tail2
  obtain ⟨rfl, _⟩ := Input.parseStrict8_sound input Err.invalidAccountData s2 s3
    vault recipient multisig keyA keyB keyC system instructions ix programId parsed
  simp [-bind_pure_comp, bind_ok_iff, unit_exists, require_ok_iff, loadU8_ok_iff,
    requireWritable_ok_iff, requireSigner_ok_iff, requireKeyNe_ok_iff,
    and_assoc] at tail3
  obtain ⟨_, _, _, _, _, _, _, _, _, signatureState, signatureRun, signatureTail⟩ := tail3
  have signatureRun' : requireThreeTransactionSigners instructions (AccountView.keyPtr keyA)
      (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) programId s3 = .ok () signatureState := signatureRun
  have same := (requireThreeTransactionSigners_exact signatureRun').1
  subst signatureState
  obtain ⟨checkedState, checked, rest⟩ := signatureTail
  obtain ⟨rfl, z0, z1, z2, z3⟩ := checkSystemProg_sound system s3 checkedState (by simpa only [requireSystemProgram_eq] using checked)
  simp [-bind_pure_comp, requireKeyEq_ok_iff,
    executable_run, AccountView.dataLen, rawLoadU64_ok_iff,
    and_assoc] at rest
  obtain ⟨_, _, _, _, owner, empty, _⟩ := rest
  exact ⟨vault, recipient, multisig, keyA, keyB, keyC, system, instructions, ix, programId,
    parsed, by simpa using empty, owner, z0, z1, z2, z3⟩

/-- A nonempty canonical first slot cannot be reinitialized. No CPI behavior,
cryptographic assumption, or successful-validation premise is needed. -/
theorem no_reinitializationAt {buffer input : Ptr} {s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen)
    (nonempty : s.readU64 (accPtr input specs 0 + ABI.accDataLenOffset) ≠ 0) :
    createVaultAt buffer input s ≠ .ok () t := by
  intro run
  obtain ⟨vault, recipient, multisig, a, b, c, system, instructions, ix, pid,
    parsed, empty, _⟩ := requires_empty run
  have facts := layout.parseStrict8_ok parsed
  obtain ⟨_, _, rfl, _⟩ := facts
  exact nonempty empty



/-- The standalone wrapper uses precisely the same body as public dispatch. -/
theorem create_wrapper (input : Ptr) (s : SvmState) :
    createVault input s = createVaultAt (s.stackSp - workspaceSize) input
      { s with stackSp := s.stackSp - workspaceSize } := rfl

/-- The shared workspace allocation changes no serialized input byte. -/
theorem serialized_stack_update {s : SvmState} {input sp : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) :
    ValidSerializedInput { s with stackSp := sp } input specs ixLen :=
  { aboveAccLo := layout.aboveAccLo
    noWrap := layout.noWrap
    lenLt64 := layout.lenLt64
    numAccsEq := layout.numAccsEq
    slotsValid := layout.slotsValid
    ixLenEq := layout.ixLenEq }

/-- No reinitialization through the allocating creation wrapper. -/
theorem no_reinitialization {input : Ptr} {s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen)
    (nonempty : s.readU64 (accPtr input specs 0 + ABI.accDataLenOffset) ≠ 0) :
    createVault input s ≠ .ok () t := by
  rw [create_wrapper]
  exact no_reinitializationAt (serialized_stack_update layout) nonempty

end VaultV1.Proofs.Create
