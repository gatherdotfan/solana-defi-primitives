import VaultV1.TransactionSigners
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs

/-- Runtime-reserved Instructions sysvar address, represented in byte-order
compatible with the handler's four little-endian 64-bit comparisons. -/
def instructionsSysvarKey : Pubkey :=
  ⟨0x66d17b1817d5a706, 0xc0c2fd5504d4da35,
    0xa57556218fc624c1, 0x000000085fcbbadb⟩

/-- The actual identifier guard establishes the complete 32-byte sysvar key
and nonduplicate account encoding, and is read-only. Authenticity of contents
at this reserved key is an explicit Solana-runtime boundary, not a local fact
implied by merely comparing public keys. -/
theorem requireInstructionsSysvar_exact {account : AccountView} {s t : SvmState}
    (run : requireInstructionsSysvar account s = .ok () t) :
    s.readU8 account = ABI.nonDupMarker ∧
    readPubkey s (AccountView.keyPtr account) = instructionsSysvarKey ∧ t = s := by
  unfold requireInstructionsSysvar at run
  rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨_, s1, hDup, hTail1⟩
  obtain ⟨hMarker, rfl⟩ := (requireNonDup_ok_iff _ _ _ _).mp hDup
  rcases (bind_ok_iff _ _ _ _ _).mp hTail1 with ⟨w0, s2, hLoad0, hTail2⟩
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoad0
  rcases (bind_ok_iff _ _ _ _ _).mp hTail2 with ⟨_, s3, hCheck0, hTail3⟩
  obtain ⟨hWord0, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hCheck0
  rcases (bind_ok_iff _ _ _ _ _).mp hTail3 with ⟨w1, s4, hLoad1, hTail4⟩
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoad1
  rcases (bind_ok_iff _ _ _ _ _).mp hTail4 with ⟨_, s5, hCheck1, hTail5⟩
  obtain ⟨hWord1, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hCheck1
  rcases (bind_ok_iff _ _ _ _ _).mp hTail5 with ⟨w2, s6, hLoad2, hTail6⟩
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoad2
  rcases (bind_ok_iff _ _ _ _ _).mp hTail6 with ⟨_, s7, hCheck2, hTail7⟩
  obtain ⟨hWord2, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hCheck2
  rcases (bind_ok_iff _ _ _ _ _).mp hTail7 with ⟨w3, s8, hLoad3, hTail8⟩
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoad3
  obtain ⟨hWord3, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hTail8
  refine ⟨hMarker, ?_, rfl⟩
  simp only [beq_iff_eq] at hWord0 hWord1 hWord2 hWord3
  simp only [UInt64.add_zero] at hWord0
  simp only [readPubkey, instructionsSysvarKey, hWord0, hWord1, hWord2, hWord3]

/-- The actual per-meta guard checks the signer bit and the complete matching
key. This is a byte-level fact; interpreting the bit as a transaction signature
uses the authenticated Instructions sysvar serialization contract. -/
theorem requireTransactionSigner_exact {slot key : Ptr} {s t : SvmState}
    (run : requireTransactionSigner slot key s = .ok () t) :
    (s.readU8 slot &&& 1) ≠ 0 ∧
    readPubkey s (slot + 1) = readPubkey s key ∧ t = s := by
  unfold requireTransactionSigner at run
  rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨flags, s1, hLoad, hTail1⟩
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp hLoad
  rcases (bind_ok_iff _ _ _ _ _).mp hTail1 with ⟨_, s2, hBit, hKey⟩
  obtain ⟨hSigner, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hBit
  obtain ⟨hEqual, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hKey
  exact ⟨by simpa using hSigner, hEqual, rfl⟩

/-- All values in this postcondition are read from the pre-state. They are not
caller-selected witnesses. The theorem covers the actual complete parser,
including its account-count and length guards and its fixed three key positions. -/
theorem requireThreeTransactionSigners_exact
    {instructions : AccountView} {keyA keyB keyC programId : Ptr} {s t : SvmState}
    (run : requireThreeTransactionSigners instructions keyA keyB keyC programId s = .ok () t) :
    let data := AccountView.dataPtr instructions
    let length := s.readU64 (instructions + ABI.accDataLenOffset)
    let payload := length - 2
    let count := (s.readU16 data).toUInt64
    let current := (s.readU16 (data + payload)).toUInt64
    let tableEnd := 2 + 2 * count
    let offset := (s.readU16 (data + (2 + 2 * current))).toUInt64
    let metasStart := offset + 2
    let metasEnd := metasStart + 264
    t = s ∧
    readPubkey s (AccountView.keyPtr instructions) = instructionsSysvarKey ∧
    length ≥ 4 ∧ current < count ∧ tableEnd ≤ payload ∧
    offset ≥ tableEnd ∧ offset + 2 ≤ payload ∧
    (s.readU16 (data + offset)).toUInt64 = 8 ∧ metasEnd + 34 ≤ payload ∧
    readPubkey s (data + metasEnd) = readPubkey s programId ∧
    ((s.readU8 (data + metasStart + 99) &&& 1) ≠ 0 ∧
      readPubkey s (data + metasStart + 99 + 1) = readPubkey s keyA) ∧
    ((s.readU8 (data + metasStart + 132) &&& 1) ≠ 0 ∧
      readPubkey s (data + metasStart + 132 + 1) = readPubkey s keyB) ∧
    ((s.readU8 (data + metasStart + 165) &&& 1) ≠ 0 ∧
      readPubkey s (data + metasStart + 165 + 1) = readPubkey s keyC) := by
  unfold requireThreeTransactionSigners at run
  rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨_, s1, hSysvar, h1⟩
  obtain ⟨_, hIdentity, rfl⟩ := requireInstructionsSysvar_exact hSysvar
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨length, s2, hLength, h2⟩
  change rawLoadU64 (instructions + ABI.accDataLenOffset) s1 = .ok length s2 at hLength
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hLength
  rcases (bind_ok_iff _ _ _ _ _).mp h2 with ⟨_, s3, hLengthCheck, h3⟩
  obtain ⟨hMinLength, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hLengthCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h3 with ⟨count, s4, hCount, h4⟩
  obtain ⟨rfl, rfl⟩ := (loadU16_ok_iff _ _ _ _ _).mp hCount
  rcases (bind_ok_iff _ _ _ _ _).mp h4 with ⟨current, s5, hCurrent, h5⟩
  obtain ⟨rfl, rfl⟩ := (loadU16_ok_iff _ _ _ _ _).mp hCurrent
  rcases (bind_ok_iff _ _ _ _ _).mp h5 with ⟨_, s6, hCurrentCheck, h6⟩
  obtain ⟨hCurrentBound, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hCurrentCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h6 with ⟨_, s7, hTableCheck, h7⟩
  obtain ⟨hTableBound, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hTableCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h7 with ⟨offset, s8, hOffset, h8⟩
  obtain ⟨rfl, rfl⟩ := (loadU16_ok_iff _ _ _ _ _).mp hOffset
  rcases (bind_ok_iff _ _ _ _ _).mp h8 with ⟨_, s9, hOffsetCheck, h9⟩
  obtain ⟨hOffsetBounds, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hOffsetCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h9 with ⟨accounts, s10, hAccounts, h10⟩
  obtain ⟨rfl, rfl⟩ := (loadU16_ok_iff _ _ _ _ _).mp hAccounts
  rcases (bind_ok_iff _ _ _ _ _).mp h10 with ⟨_, s11, hAccountsCheck, h11⟩
  obtain ⟨hAccountCount, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hAccountsCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h11 with ⟨_, s12, hMetasCheck, h12⟩
  obtain ⟨hMetasBound, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hMetasCheck
  rcases (bind_ok_iff _ _ _ _ _).mp h12 with ⟨_, s13, hProgram, h13⟩
  obtain ⟨hProgramKey, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hProgram
  rcases (bind_ok_iff _ _ _ _ _).mp h13 with ⟨_, s14, hSignerA, h14⟩
  obtain ⟨hFlagA, hKeyA, rfl⟩ := requireTransactionSigner_exact hSignerA
  rcases (bind_ok_iff _ _ _ _ _).mp h14 with ⟨_, s15, hSignerB, h15⟩
  obtain ⟨hFlagB, hKeyB, rfl⟩ := requireTransactionSigner_exact hSignerB
  obtain ⟨hFlagC, hKeyC, rfl⟩ := requireTransactionSigner_exact h15
  simp only [decide_eq_true_eq] at hMinLength hCurrentBound hTableBound hMetasBound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOffsetBounds
  simp only [beq_iff_eq] at hAccountCount
  simp only [UInt64.add_zero] at *
  exact ⟨trivial, hIdentity, hMinLength, hCurrentBound, hTableBound,
    hOffsetBounds.1, hOffsetBounds.2, hAccountCount, hMetasBound, hProgramKey,
    ⟨hFlagA, hKeyA⟩, ⟨hFlagB, hKeyB⟩, ⟨hFlagC, hKeyC⟩⟩

/-- Widening a serialized `u16` index and adding the largest fixed parser
offset cannot overflow a 64-bit machine word. -/
theorem widened_offset_exact (offset : UInt16) (extra : UInt64) (hExtra : extra.toNat ≤ 300) :
    (offset.toUInt64 + extra).toNat = offset.toNat + extra.toNat := by
  have hOffset := offset.toNat_lt
  apply u64_add_toNat_noWrap
  simp only [UInt16.toNat_toUInt64]
  omega

theorem widened_table_exact (count : UInt16) :
    (2 + 2 * count.toUInt64 : UInt64).toNat = 2 + 2 * count.toNat := by
  have hCount := count.toNat_lt
  have hMul : (2 * count.toUInt64 : UInt64).toNat = 2 * count.toNat := by
    rw [UInt64.toNat_mul]
    change (2 * count.toNat) % 2 ^ 64 = 2 * count.toNat
    apply Nat.mod_eq_of_lt
    omega
  have hAdd := u64_add_toNat_noWrap (a := 2) (b := 2 * count.toUInt64)
    (by
      change 2 + (2 * count.toUInt64 : UInt64).toNat < 2 ^ 64
      rw [hMul]
      omega)
  change (2 + 2 * count.toUInt64 : UInt64).toNat = 2 + (2 * count.toUInt64 : UInt64).toNat at hAdd
  rw [hMul] at hAdd
  exact hAdd

/-- The machine guards imply genuine natural-number bounds for all fixed
signer-meta reads and the current instruction's 32-byte program ID. No modular
arithmetic shortcut can turn an out-of-range offset into a valid one. -/
theorem parser_ranges {length : UInt64} {count current offset : UInt16}
    (hLength : length ≥ 4)
    (hCurrent : current.toUInt64 < count.toUInt64)
    (hTable : (2 + 2 * count.toUInt64 : UInt64) ≤ length - 2)
    (hOffset : offset.toUInt64 ≥ (2 + 2 * count.toUInt64 : UInt64))
    (hEnd : (offset.toUInt64 + 2 + 264 + 34 : UInt64) ≤ length - 2) :
    2 + 2 * current.toNat + 2 ≤ length.toNat - 2 ∧
    2 + 2 * count.toNat ≤ offset.toNat ∧
    offset.toNat + 2 + 99 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 132 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 165 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 264 + 32 ≤ length.toNat - 2 := by
  have hLenNat : 4 ≤ length.toNat := UInt64.le_iff_toNat_le.mp hLength
  have hCurrentNat : current.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hCurrent
  have hSub : (length - 2).toNat = length.toNat - 2 :=
    UInt64.toNat_sub_of_le length 2 (UInt64.le_iff_toNat_le.mpr (by
      change 2 ≤ length.toNat
      omega))
  have hTableNat := UInt64.le_iff_toNat_le.mp hTable
  rw [widened_table_exact, hSub] at hTableNat
  have hOffsetNat := UInt64.le_iff_toNat_le.mp hOffset
  rw [widened_table_exact, UInt16.toNat_toUInt64] at hOffsetNat
  have hEndNat := UInt64.le_iff_toNat_le.mp hEnd
  have hEndEq : (offset.toUInt64 + 2 + 264 + 34 : UInt64) = offset.toUInt64 + 300 := by
    simp only [UInt64.add_assoc]
    rfl
  rw [hEndEq, widened_offset_exact offset 300 (by decide), hSub] at hEndNat
  change offset.toNat + 300 ≤ length.toNat - 2 at hEndNat
  omega

theorem requireTransactionSigner_succeeds (slot key : Ptr) (s : SvmState)
    (hFlag : (s.readU8 slot &&& 1) ≠ 0)
    (hKey : readPubkey s (slot + 1) = readPubkey s key) :
    requireTransactionSigner slot key s = .ok () s := by
  unfold requireTransactionSigner
  simp [bind_ok_iff, loadU8_ok_iff, require_ok_iff, requireKeyEq_ok_iff, hFlag, hKey]

theorem requireInstructionsSysvar_succeeds (account : AccountView) (s : SvmState)
    (hMarker : s.readU8 account = ABI.nonDupMarker)
    (hKey : readPubkey s (AccountView.keyPtr account) = instructionsSysvarKey) :
    requireInstructionsSysvar account s = .ok () s := by
  have h0 := congrArg Pubkey.w0 hKey
  have h1 := congrArg Pubkey.w1 hKey
  have h2 := congrArg Pubkey.w2 hKey
  have h3 := congrArg Pubkey.w3 hKey
  simp only [readPubkey, instructionsSysvarKey] at h0 h1 h2 h3
  have hDup : requireNonDup account Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff _ _ _ _).mpr ⟨hMarker, rfl⟩
  unfold requireInstructionsSysvar
  simp [bind_ok_iff, hDup, loadU64_ok_iff, require_ok_iff, h0, h1, h2, h3]

/-- Bounds theorem is connected to the executed parser, not only to a separate
integer model. All spans are byte offsets within the Instructions payload. -/
theorem requireThreeTransactionSigners_ranges
    {instructions : AccountView} {keyA keyB keyC programId : Ptr} {s t : SvmState}
    (run : requireThreeTransactionSigners instructions keyA keyB keyC programId s = .ok () t) :
    let data := AccountView.dataPtr instructions
    let length := s.readU64 (instructions + ABI.accDataLenOffset)
    let count := s.readU16 data
    let current := s.readU16 (data + (length - 2))
    let offset := s.readU16 (data + (2 + 2 * current.toUInt64))
    2 + 2 * current.toNat + 2 ≤ length.toNat - 2 ∧
    2 + 2 * count.toNat ≤ offset.toNat ∧
    offset.toNat + 2 + 99 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 132 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 165 + 33 ≤ length.toNat - 2 ∧
    offset.toNat + 2 + 264 + 32 ≤ length.toNat - 2 := by
  obtain ⟨_, _, hLength, hCurrent, hTable, hOffset, _, _, hEnd, _⟩ :=
    requireThreeTransactionSigners_exact run
  exact parser_ranges hLength hCurrent hTable hOffset hEnd

/-- Concrete byte facts sufficient for creation's signer check. These describe
the input serialization, without assuming execution success or its conclusion. -/
def ValidCreationSignerBytes (instructions : AccountView)
    (keyA keyB keyC programId : Ptr) (s : SvmState) : Prop :=
  let data := AccountView.dataPtr instructions
  let length := s.readU64 (instructions + ABI.accDataLenOffset)
  let payload := length - 2
  let count := (s.readU16 data).toUInt64
  let current := (s.readU16 (data + payload)).toUInt64
  let tableEnd := 2 + 2 * count
  let offset := (s.readU16 (data + (2 + 2 * current))).toUInt64
  let metasStart := offset + 2
  let metasEnd := metasStart + 264
  s.readU8 instructions = ABI.nonDupMarker ∧
  readPubkey s (AccountView.keyPtr instructions) = instructionsSysvarKey ∧
  length ≥ 4 ∧ current < count ∧ tableEnd ≤ payload ∧
  offset ≥ tableEnd ∧ offset + 2 ≤ payload ∧
  (s.readU16 (data + offset)).toUInt64 = 8 ∧ metasEnd + 34 ≤ payload ∧
  readPubkey s (data + metasEnd) = readPubkey s programId ∧
  ((s.readU8 (data + metasStart + 99) &&& 1) ≠ 0 ∧
    readPubkey s (data + metasStart + 99 + 1) = readPubkey s keyA) ∧
  ((s.readU8 (data + metasStart + 132) &&& 1) ≠ 0 ∧
    readPubkey s (data + metasStart + 132 + 1) = readPubkey s keyB) ∧
  ((s.readU8 (data + metasStart + 165) &&& 1) ≠ 0 ∧
    readPubkey s (data + metasStart + 165 + 1) = readPubkey s keyC)

/-- Constructive full-parser execution for every input meeting its byte-level
format and signature requirements, with no change to VM state. -/
theorem requireThreeTransactionSigners_succeeds
    (instructions : AccountView) (keyA keyB keyC programId : Ptr) (s : SvmState)
    (valid : ValidCreationSignerBytes instructions keyA keyB keyC programId s) :
    requireThreeTransactionSigners instructions keyA keyB keyC programId s = .ok () s := by
  obtain ⟨hMarker, hIdentity, hLength, hCurrent, hTable, hOffset, hOffsetEnd,
    hAccounts, hEnd, hProgram, hA, hB, hC⟩ := valid
  have hSysvar := requireInstructionsSysvar_succeeds instructions s hMarker hIdentity
  have hSignerA := requireTransactionSigner_succeeds _ keyA s hA.1 hA.2
  have hSignerB := requireTransactionSigner_succeeds _ keyB s hB.1 hB.2
  have hSignerC := requireTransactionSigner_succeeds _ keyC s hC.1 hC.2
  have hProgramKey := (requireKeyEq_ok_iff _ _ Err.invalidArgument s s).mpr
    (And.intro hProgram rfl)
  unfold requireThreeTransactionSigners
  simp only [Bind.bind, SolanaM.bind, hSysvar, AccountView.dataLen, rawLoadU64,
    loadU16, rawLoadU16, SolanaM.require, SolanaM.pure, hLength, hCurrent, hTable, hOffset,
    hOffsetEnd, hAccounts, hEnd, hProgramKey, hSignerA, hSignerB, hSignerC,
    UInt64.add_zero, decide_true, Bool.true_and, beq_self_eq_true, ite_true]

end VaultV1.Proofs
