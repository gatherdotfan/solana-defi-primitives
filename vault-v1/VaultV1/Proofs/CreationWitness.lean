import VaultV1.Proofs.CreationWitnessKeys
import VaultV1.Proofs.CreateSuccess
import VaultV1.Proofs.CreateSerializedGeometry
import LeanSVM.Verify.WitnessAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
namespace VaultV1.Proofs.CreationWitness
open CreationWitnessKeys

def program : Pubkey := ⟨85, 0, 0, 0⟩
def createKey : Pubkey := ⟨86, 0, 0, 0⟩
/-- Runtime account owners from solana-sdk-ids 3.1.0; these metadata inputs
are still not a proof of the external account loader. -/
def sysvarOwner : Pubkey := ⟨0x29f7751817d5a706, 0x2061218f40933dc7, 0x288ce0768cd87e06, 0x6094c17f⟩
def nativeLoader : Pubkey := ⟨0x28a48b14bf848705, 0xf1a988485712b02f, 0x45c065f7ad7da053, 0x8003979a5c⟩
def squadsProgram : Pubkey :=
  ⟨0x6823e247cec48106, 0x09af87c85e55b1b8, 0xf5a36cb6fb7efc2e, 0xa8b79cacd468bf2f⟩
def keyA : Pubkey := ⟨0x5f177da80e773981, 0xcc7e4cc36654a356, 0xa237eeb4918a8dcb, 0x94b3c98f5b0ff65d⟩
def keyB : Pubkey := ⟨0x95f10974dde3888a, 0x725dba3c2ddb52fd, 0x1b12941dbf0967ca, 0x5c6f0fb4018874f3⟩
def keyC : Pubkey := ⟨0xc6c2d128c62849ed, 0x619559903803e9ea, 0x36f9635c3a275929, 0xd13787ac1446c136⟩
def multisig : Pubkey := ⟨0x3aa8a393e44430b6, 0x2ebec9307dfc5179, 0x42c69c6960c0a4ae, 0x983cc695b95c0fda⟩
def custody : Pubkey := ⟨0xc6f28b18877fb0af, 0x1930217f97be92d, 0xf7927c8a16f526e5, 0x18239c4ef85818f1⟩
def vault : Pubkey := ⟨0xe00836d2ac2067c6, 0x638de3e32edd9459, 0x92f79a6c3d4738c3, 0x373c55a0a0cb1d7⟩

/-- Squads allocates the optional rent collector's full 32-byte capacity even
when the serialized option is None (pinned Multisig::size). -/
def multisigPieces : List BufPiece :=
  [.word Squads.multisigDiscriminator, .pub createKey, .zeros 32, .u16 2,
   .u32 0, .word 321, .word 300, .u8 0, .u8 251, .u32 3,
   .pub keyA, .u8 3, .pub keyB, .u8 6, .pub keyC, .u8 7, .zeros 32]

/-- One top-level creation instruction; account flags use the Instructions
sysvar's signer/writable bits, with all three original keys signing. -/
def instructionsPieces : List BufPiece :=
  [.u16 1, .u16 4, .u16 8,
   .u8 2, .pub vault, .u8 0, .pub custody, .u8 0, .pub multisig,
   .u8 1, .pub keyA, .u8 1, .pub keyB, .u8 1, .pub keyC,
   .u8 0, .pub Pubkey.zero, .u8 0, .pub instructionsSysvarKey,
   .pub program, .u16 2, .u8 0, .u8 0, .u16 0]

def accounts : List ChainAcct :=
  [mkAcct vault Pubkey.zero 10000000000 (baOfPieces []),
   mkAcct custody Pubkey.zero 1000000 (baOfPieces []),
   mkAcct multisig squadsProgram 10000000 (baOfPieces multisigPieces),
   mkAcct keyA Pubkey.zero 1000000 (baOfPieces []),
   mkAcct keyB Pubkey.zero 1000000 (baOfPieces []),
   mkAcct keyC Pubkey.zero 1000000 (baOfPieces []),
   mkAcct Pubkey.zero nativeLoader 1 (baOfPieces []) true,
   mkAcct instructionsSysvarKey sysvarOwner 0 (baOfPieces instructionsPieces)]

def chain : Chain := mkChain 0 accounts
def metas : List TxAccMeta :=
  [⟨vault, true⟩, ⟨custody, false⟩, ⟨multisig, false⟩,
   ⟨keyA, false⟩, ⟨keyB, false⟩, ⟨keyC, false⟩, ⟨Pubkey.zero, false⟩,
   ⟨instructionsSysvarKey, false⟩]
def signers : List Pubkey := [keyA, keyB, keyC]
def instruction : ByteArray := ⟨#[0, 0]⟩

def spec (key owner : Pubkey) (lamports dataLen : UInt64)
    (isSigner isWritable isExecutable : UInt8 := 0) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker, key, owner, lamports, dataLen,
    isSigner, isWritable, isExecutable }

def specs : List SerializedAccSpec :=
  [spec vault Pubkey.zero 10000000000 0 0 1,
   spec custody Pubkey.zero 1000000 0,
   spec multisig squadsProgram 10000000 231,
   spec keyA Pubkey.zero 1000000 0 1,
   spec keyB Pubkey.zero 1000000 0 1,
   spec keyC Pubkey.zero 1000000 0 1,
   spec Pubkey.zero nativeLoader 1 0 0 0 1,
   spec instructionsSysvarKey sysvarOwner 0 308]

def pieces : List (List BufPiece) :=
  [[], [], multisigPieces, [], [], [], [], instructionsPieces]
def pairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (pieces.zip specs).map fun (ps, sp) => (ps, piecesLen ps, sp)

def initial : SvmState := fastSerializeTx chain specs pairs 8 (totalAccsBytes specs) instruction program

theorem specs_exact : txAccSpecs chain metas signers = specs := by decide +kernel

theorem serialized : serializeTx chain metas signers instruction program = initial := by
  apply fastSerializeMem_eq_serializeTx _ _ _ _ _ _ _ _ _ specs_exact
  · decide
  · intro j h1 h2
    have bound : j < 8 := by simpa [metas, specs] using h1
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel +revert
  · rfl
  · rfl

theorem bounds : AgaveTxBounds chain metas signers instruction := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m member
    simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel +revert
  · rw [specs_exact]
    decide

theorem layout : ValidSerializedInput initial ACC_MEM_LO specs 2 := by
  have h := serializeTx_valid_input_of_bounds chain metas signers instruction program bounds
  rw [serialized, specs_exact] at h
  exact h

def prepared : SvmState := Withdrawal.workspaceState initial
def buffer : Ptr := STACK_MEM_HI - workspaceSize
def slot (i : Nat) : Ptr := accPtr ACC_MEM_LO specs i
def ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 2⟩
def pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 2

theorem signer_bytes : ValidCreationSignerBytes (slot 7)
    (AccountView.keyPtr (slot 3)) (AccountView.keyPtr (slot 4))
    (AccountView.keyPtr (slot 5)) pid prepared := by
  unfold ValidCreationSignerBytes
  decide +kernel

theorem system_key : Create.SystemKey prepared (slot 6) := by
  unfold Create.SystemKey
  decide +kernel

theorem preflight : Create.CreationPreflight prepared ACC_MEM_LO
    (slot 0) (slot 1) (slot 3) (slot 4) (slot 5) (slot 6) (slot 7) ix pid := by
  constructor
  all_goals first | exact signer_bytes | exact system_key | decide +kernel

theorem configuration : Squads.ConfigurationFacts prepared (slot 2)
    (AccountView.keyPtr (slot 3)) (AccountView.keyPtr (slot 4)) (AccountView.keyPtr (slot 5))
    (Squads.bumpOffset prepared (slot 2)) := by
  unfold Squads.ConfigurationFacts Squads.PinnedOwner Squads.ZeroKey Squads.VotingMember
  decide +kernel

private theorem external_span (b p : Ptr) (n : Nat)
    (nz : p ≠ 0) (bound : p.toNat + n ≤ 2 ^ 64) (above : b.toNat + 160 ≤ p.toNat) :
    SquadsAddresses.ExternalSpan b p n := by
  refine ⟨nz, bound, ?_⟩
  intro x lo hi
  change ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 160)
  omega

theorem squads_geometry : SquadsAddresses.AddressGeometryAt (buffer + squadsWorkspaceOff)
    (slot 2) (slot 1) (Squads.bumpOffset prepared (slot 2)) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals apply external_span
  all_goals decide +kernel

theorem multisig_pda : tryFindPda
    (SquadsAddresses.namespaceBytes ++ SquadsAddresses.namespaceBytes ++
      prepared.readBytes (AccountView.dataPtr (slot 2) + 8) 32)
    SquadsAddresses.programBytes = some (prepared.readBytes (AccountView.keyPtr (slot 2)) 32, 251) := by
  have seed : prepared.readBytes (AccountView.dataPtr (slot 2) + 8) 32 = createKeyBytes := by decide +kernel
  have key : prepared.readBytes (AccountView.keyPtr (slot 2)) 32 = multisigBytes := by decide +kernel
  rw [seed, key]
  exact multisig_canonical

theorem custody_pda : tryFindPda
    (SquadsAddresses.namespaceBytes ++ prepared.readBytes (AccountView.keyPtr (slot 2)) 32 ++
      SquadsAddresses.vaultLabelBytes ++ [prepared.readU8 (ix.ptr + 1)])
    SquadsAddresses.programBytes = some (prepared.readBytes (AccountView.keyPtr (slot 1)) 32, 255) := by
  have m : prepared.readBytes (AccountView.keyPtr (slot 2)) 32 = multisigBytes := by decide +kernel
  have r : prepared.readBytes (AccountView.keyPtr (slot 1)) 32 = custodyBytes := by decide +kernel
  have index : prepared.readU8 (ix.ptr + 1) = 0 := by decide +kernel
  rw [m, r, index]
  exact custody_canonical

theorem vault_pda : tryFindPda
    (Create.namespaceBytes ++ prepared.readBytes (AccountView.keyPtr (slot 1)) 32)
    prepared.callerProgramId = some (prepared.readBytes (AccountView.keyPtr (slot 0)) 32, 255) := by
  have r : prepared.readBytes (AccountView.keyPtr (slot 1)) 32 = custodyBytes := by decide +kernel
  have v : prepared.readBytes (AccountView.keyPtr (slot 0)) 32 = vaultBytes := by decide +kernel
  have p : prepared.callerProgramId = programBytes := by decide
  rw [r, v, p]
  exact vault_canonical

theorem initializer : Create.InitializerInputs (buffer + initWorkspaceOff) prepared
    (slot 0) (slot 1) (slot 6) pid 255 false := by
  refine {
    geometry := ?_
    native := rfl
    systemKey := system_key
    owner := ?_
    empty := ?_
    programNotSystem := ?_
    programIdentity := ?_
    programLength := ?_
    canonical := vault_pda
    slot := ?_
    baselineGeometry := ?_
    baselineOrder := ?_
    baselineConsistent := ?_
    budget := ?_ }
  · constructor
    all_goals decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · intro sl member
    change sl ∈ ([] : List (Ptr × Bool)) at member
    cases member
  · intro sl member
    change sl ∈ ([] : List (Ptr × Bool)) at member
    cases member
  · intro baseline eq
    change (none : Option (Ptr → UInt8)) = some baseline at eq
    cases eq
  · decide

theorem inputs : Create.CreationInputs buffer ACC_MEM_LO prepared
    (slot 0) (slot 1) (slot 2) (slot 3) (slot 4) (slot 5) (slot 6) (slot 7)
    ix pid 251 255 255 false specs := by
  refine {
    layout := Withdrawal.workspace_layout layout
    count := rfl
    markers := ?_
    slots := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    preflight := preflight
    workspace := by decide
    nonzero := by decide
    aligned := by decide
    accounts := ?_
    ixAbove := by decide
    ixBound := by decide
    supported := by unfold SupportedRent; decide
    funded := by decide +kernel
    configuration := configuration
    squadsGeometry := squads_geometry
    recipientMarker := by decide +kernel
    multisigPda := multisig_pda
    storedBump := by decide +kernel
    custodyPda := custody_pda
    initializer := initializer }
  · intro i bound
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel +revert
  · intro p member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide

/-- A concrete valid initial account database reaches successful real public
creation by applying the universal constructive theorem. No handler execution
is discharged by evaluation, and no success premise is supplied. -/
theorem public_creation_succeeds :
    ∃ post, entrypoint ACC_MEM_LO (serializeTx chain metas signers instruction program) = .ok () post := by
  rw [serialized]
  exact Create.public_create_from_serialized ACC_MEM_LO initial
    (slot 0) (slot 1) (slot 2) (slot 3) (slot 4) (slot 5) (slot 6) (slot 7)
    ix pid 251 255 255 false specs layout inputs

/-- The modeled transaction signers are distinct regular curve keys, not PDAs. -/
theorem signers_are_regular : signers.Nodup ∧ ∀ key ∈ signers, ¬ ConcreteIsOffCurvePda key := by
  refine ⟨by decide, ?_⟩
  intro key member
  simp only [signers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals rw [concreteIsOffCurvePda_iff, ed25519IsOnCurve_eq_isOnCurveBytes]
  · have bytes : pubkeyToBytes keyA = keyABytes := by decide
    rw [bytes, keyA_on_curve]
    decide
  · have bytes : pubkeyToBytes keyB = keyBBytes := by decide
    rw [bytes, keyB_on_curve]
    decide
  · have bytes : pubkeyToBytes keyC = keyCBytes := by decide
    rw [bytes, keyC_on_curve]
    decide

end VaultV1.Proofs.CreationWitness
