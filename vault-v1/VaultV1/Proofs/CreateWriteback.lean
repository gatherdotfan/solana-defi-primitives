import VaultV1.Proofs.CreateNative

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The actual native Allocate proposal, including both length copies. -/
def allocationProposal (mem : Ptr → UInt8) (acc : CpiAccountInfo) : Ptr → UInt8 :=
  memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) 144)
    (acc.lamportsPtr + 8) 144) acc.dataPtr 144

private theorem raw_word_same (mem : Ptr → UInt8) (p value : Ptr) :
    memReadU64 (memWriteU64 mem p value) p = value := by
  have state : ({mem := mem} : SvmState).mem = mem := rfl
  rw [← state, memWriteU64_eq_writeU64_fun, memReadU64_eq_readU64]
  exact SvmState.readU64_writeU64_same ..

private theorem raw_word_frame (before after : Ptr → UInt8) (p : Ptr)
    (bound : p.toNat + 8 ≤ 2 ^ 64)
    (frame : ∀ x, inSpan p 8 x → after x = before x) :
    memReadU64 after p = memReadU64 before p :=
  readU64_eq_of_memEqRange (s1 := {mem := after}) (s2 := {mem := before}) bound frame

/-- Serialized owner/data/length geometry, independent of successful execution. -/
structure AllocateGeometry (acc : CpiAccountInfo) : Prop where
  infoBound : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  lengthBound : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64
  dataBound : acc.dataPtr.toNat + 144 ≤ 2 ^ 64
  lengthsSeparate : spansDisjoint (acc.lamportsPtr + 8) 8 (acc.infoPtr + 16) 8
  infoDataSeparate : spansDisjoint acc.dataPtr 144 (acc.infoPtr + 16) 8
  lengthDataSeparate : spansDisjoint acc.dataPtr 144 (acc.lamportsPtr + 8) 8

/-- Exact new length words follow from native stores and zeroing. -/
theorem allocation_proposal_lengths (mem : Ptr → UInt8) (acc : CpiAccountInfo)
    (geometry : AllocateGeometry acc) :
    memReadU64 (allocationProposal mem acc) (acc.infoPtr + 16) = 144 ∧
    memReadU64 (allocationProposal mem acc) (acc.lamportsPtr + 8) = 144 := by
  have cleared (p : Ptr) (bound : p.toNat + 8 ≤ 2 ^ 64)
      (separate : spansDisjoint acc.dataPtr 144 p 8) :
      memReadU64 (allocationProposal mem acc) p =
        memReadU64 (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) 144)
          (acc.lamportsPtr + 8) 144) p := by
    apply raw_word_frame _ _ p bound
    intro x inside
    exact memZeroBytes_outside _ acc.dataPtr x 144 geometry.dataBound
      (not_inSpan_of_spansDisjoint separate inside)
  constructor
  · rw [cleared _ geometry.infoBound geometry.infoDataSeparate]
    have same := raw_word_frame (memWriteU64 mem (acc.infoPtr + 16) 144)
      (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) 144) (acc.lamportsPtr + 8) 144)
      (acc.infoPtr + 16) geometry.infoBound (fun x inside =>
        memWriteU64_outside _ (acc.lamportsPtr + 8) x 144 geometry.lengthBound
          (not_inSpan_of_spansDisjoint geometry.lengthsSeparate inside))
    rw [same, raw_word_same]
  · rw [cleared _ geometry.lengthBound geometry.lengthDataSeparate, raw_word_same]

theorem allocation_proposal_frame (mem : Ptr → UInt8) (acc : CpiAccountInfo)
    (geometry : AllocateGeometry acc) (x : Ptr)
    (outsideInfo : ¬ inSpan (acc.infoPtr + 16) 8 x)
    (outsideLength : ¬ inSpan (acc.lamportsPtr + 8) 8 x)
    (outsideData : ¬ inSpan acc.dataPtr 144 x) : allocationProposal mem acc x = mem x := by
  unfold allocationProposal
  rw [memZeroBytes_outside _ _ _ _ geometry.dataBound outsideData,
    memWriteU64_outside _ _ _ _ geometry.lengthBound outsideLength,
    memWriteU64_outside _ _ _ _ geometry.infoBound outsideInfo]

/-- The native allocation proposal preserves its lamports exactly. -/
theorem allocation_proposal_balance (mem : Ptr → UInt8) (acc : CpiAccountInfo)
    (geometry : AllocateGeometry acc)
    (bound : acc.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (infoSeparate : spansDisjoint (acc.infoPtr + 16) 8 acc.lamportsPtr 8)
    (lengthSeparate : spansDisjoint (acc.lamportsPtr + 8) 8 acc.lamportsPtr 8)
    (dataSeparate : spansDisjoint acc.dataPtr 144 acc.lamportsPtr 8) :
    memReadU64 (allocationProposal mem acc) acc.lamportsPtr = memReadU64 mem acc.lamportsPtr := by
  apply raw_word_frame _ _ _ bound
  intro x inside
  exact allocation_proposal_frame mem acc geometry x
    (not_inSpan_of_spansDisjoint infoSeparate inside)
    (not_inSpan_of_spansDisjoint lengthSeparate inside)
    (not_inSpan_of_spansDisjoint dataSeparate inside)

/-- Allocate's actual proposed length satisfies the CPI growth checks. -/
theorem allocation_data_lengths_valid (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc])
    (geometry : AllocateGeometry acc) (empty : acc.dataLen = 0)
    (originalLength : memReadU64 mem (acc.lamportsPtr + 8) = 0) :
    cpiDataLensValid mem (allocationProposal mem acc) inv inv.infos = true := by
  obtain ⟨infoLength, slotLength⟩ := allocation_proposal_lengths mem acc geometry
  simp [cpiDataLensValid, accounts, empty, originalLength, infoLength, slotLength,
    MAX_ACCOUNT_DATA_LEN, MAX_PERMITTED_DATA_INCREASE]

/-- Allocation contributes exactly 144 bytes to the transaction's growth budget. -/
theorem allocation_growth (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc])
    (geometry : AllocateGeometry acc) (empty : acc.dataLen = 0)
    (writable : cpiMetaAllowsWrite mem inv acc = true)
    (owned : memEq32 mem acc.ownerPtr inv.progKeyPtr = true) :
    cpiTotalDataIncrease mem (allocationProposal mem acc) inv inv.infos = 144 := by
  have infoLength := (allocation_proposal_lengths mem acc geometry).1
  simp [cpiTotalDataIncrease, accounts, writable, owned, infoLength, empty,
    MAX_PERMITTED_DATA_INCREASE]

/-- The same native proposal satisfies committed writeback's balance and owner
rules, derived from input geometry and empty initial data. -/
theorem allocation_committed_writeback (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc])
    (geometry : AllocateGeometry acc) (empty : acc.dataLen = 0)
    (bound : acc.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (infoSeparate : spansDisjoint (acc.infoPtr + 16) 8 acc.lamportsPtr 8)
    (lengthSeparate : spansDisjoint (acc.lamportsPtr + 8) 8 acc.lamportsPtr 8)
    (dataSeparate : spansDisjoint acc.dataPtr 144 acc.lamportsPtr 8) :
    cpiCommittedWritebackOk mem (allocationProposal mem acc) inv = true := by
  have balance := allocation_proposal_balance mem acc geometry bound infoSeparate lengthSeparate dataSeparate
  simp [cpiCommittedWritebackOk, accounts, cpiLamportsSumDedup, empty, balance]

/-- The actual native Assign proposal uses a snapshot copy of the new owner. -/
def assignmentProposal (mem : Ptr → UInt8) (acc : CpiAccountInfo) (newOwner : Ptr) : Ptr → UInt8 :=
  memCopyBytes mem acc.ownerPtr newOwner 32

private theorem assignment_word (mem : Ptr → UInt8) (acc : CpiAccountInfo) (newOwner p : Ptr)
    (ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64) (bound : p.toNat + 8 ≤ 2 ^ 64)
    (separate : spansDisjoint acc.ownerPtr 32 p 8) :
    memReadU64 (assignmentProposal mem acc newOwner) p = memReadU64 mem p := by
  apply raw_word_frame _ _ _ bound
  intro x inside
  exact memCopyBytes_outside _ acc.ownerPtr newOwner x 32 ownerBound
    (not_inSpan_of_spansDisjoint separate inside)

/-- Assign's copied owner cannot alter either already-allocated length word. -/
theorem assignment_data_lengths_valid (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc]) (newOwner : Ptr)
    (ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (infoBound : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64)
    (lengthBound : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (infoSeparate : spansDisjoint acc.ownerPtr 32 (acc.infoPtr + 16) 8)
    (lengthSeparate : spansDisjoint acc.ownerPtr 32 (acc.lamportsPtr + 8) 8)
    (size : acc.dataLen = 144)
    (originalInfo : memReadU64 mem (acc.infoPtr + 16) = 144)
    (originalLength : memReadU64 mem (acc.lamportsPtr + 8) = 144) :
    cpiDataLensValid mem (assignmentProposal mem acc newOwner) inv inv.infos = true := by
  have info := assignment_word mem acc newOwner (acc.infoPtr + 16) ownerBound infoBound infoSeparate
  have slotLen := assignment_word mem acc newOwner (acc.lamportsPtr + 8) ownerBound lengthBound lengthSeparate
  simp [cpiDataLensValid, accounts, size, info, slotLen, originalInfo, originalLength,
    MAX_ACCOUNT_DATA_LEN, MAX_PERMITTED_DATA_INCREASE]

/-- Assign adds no data-growth charge. -/
theorem assignment_growth (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc]) (newOwner : Ptr)
    (ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (infoBound : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64)
    (infoSeparate : spansDisjoint acc.ownerPtr 32 (acc.infoPtr + 16) 8)
    (originalInfo : memReadU64 mem (acc.infoPtr + 16) = acc.dataLen) :
    cpiTotalDataIncrease mem (assignmentProposal mem acc newOwner) inv inv.infos = 0 := by
  have info := assignment_word mem acc newOwner (acc.infoPtr + 16) ownerBound infoBound infoSeparate
  simp [cpiTotalDataIncrease, accounts, info, originalInfo]

/-- Assign's native proposal preserves lamports and satisfies the permitted
owner-change rule because the input account is System-owned. -/
theorem assignment_committed_writeback (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc]) (newOwner : Ptr)
    (ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (balanceBound : acc.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : spansDisjoint acc.ownerPtr 32 acc.lamportsPtr 8)
    (owned : memEq32 mem acc.ownerPtr inv.progKeyPtr = true) :
    cpiCommittedWritebackOk mem (assignmentProposal mem acc newOwner) inv = true := by
  have balance := assignment_word mem acc newOwner acc.lamportsPtr ownerBound balanceBound separate
  simp [cpiCommittedWritebackOk, accounts, cpiLamportsSumDedup, owned, balance]

private theorem span_sub_lt {p x n : Ptr} (inside : inSpan p n x) : x - p < n := by
  have le : p ≤ x := UInt64.le_iff_toNat_le.mpr inside.1
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x p le]
  exact Nat.sub_lt_left_of_lt_add inside.1 inside.2

/-- Every byte changed by Allocate is admitted by the actual runtime writeback
window, in direct and committed mode. Hence filtering loses no native effect. -/
theorem allocation_writeback_exact (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc]) (mode : CpiWritebackMode)
    (geometry : AllocateGeometry acc) (empty : acc.dataLen = 0)
    (writable : cpiMetaAllowsWrite mem inv acc = true)
    (owned : memEq32 mem acc.ownerPtr inv.progKeyPtr = true) (x : Ptr) :
    (if cpiAddrWritable mem (allocationProposal mem acc) inv x mode then
      allocationProposal mem acc x else mem x) = allocationProposal mem acc x := by
  have infoLength := (allocation_proposal_lengths mem acc geometry).1
  have allowed (part : inSpan (acc.infoPtr + 16) 8 x ∨
      inSpan (acc.lamportsPtr + 8) 8 x ∨ inSpan acc.dataPtr 144 x) :
      cpiAddrWritable mem (allocationProposal mem acc) inv x mode = true := by
    rcases part with info | slotLen | data
    all_goals
      have sub := span_sub_lt (by assumption)
      simp [cpiAddrWritable, accounts, cpiAccountWritable, cpiWriteWindowOf, writable, owned,
        empty, infoLength, cpiWritebackDataLen, cpiCappedDataLen, MAX_ACCOUNT_DATA_LEN,
        MAX_PERMITTED_DATA_INCREASE, CpiWriteWindow.contains, sub]
  by_cases info : inSpan (acc.infoPtr + 16) 8 x
  · simp only [allowed (Or.inl info), ↓reduceIte]
  by_cases slotLen : inSpan (acc.lamportsPtr + 8) 8 x
  · simp only [allowed (Or.inr (Or.inl slotLen)), ↓reduceIte]
  by_cases data : inSpan acc.dataPtr 144 x
  · simp only [allowed (Or.inr (Or.inr data)), ↓reduceIte]
  rw [allocation_proposal_frame mem acc geometry x info slotLen data]
  split <;> rfl

/-- Every native owner-copy byte is admitted by the runtime writeback window. -/
theorem assignment_writeback_exact (mem : Ptr → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (accounts : inv.infos = [acc]) (newOwner : Ptr) (mode : CpiWritebackMode)
    (ownerBound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (writable : cpiMetaAllowsWrite mem inv acc = true)
    (owned : memEq32 mem acc.ownerPtr inv.progKeyPtr = true) (x : Ptr) :
    (if cpiAddrWritable mem (assignmentProposal mem acc newOwner) inv x mode then
      assignmentProposal mem acc newOwner x else mem x) = assignmentProposal mem acc newOwner x := by
  by_cases inside : inSpan acc.ownerPtr 32 x
  · have sub := span_sub_lt inside
    have allowed : cpiAddrWritable mem (assignmentProposal mem acc newOwner) inv x mode = true := by
      simp [cpiAddrWritable, accounts, cpiAccountWritable, cpiWriteWindowOf, writable, owned,
        CpiWriteWindow.contains, sub]
    simp only [allowed, ↓reduceIte]
  · have frame := memCopyBytes_outside mem acc.ownerPtr newOwner x 32 ownerBound inside
    change assignmentProposal mem acc newOwner x = mem x at frame
    rw [frame]
    split <;> rfl

end VaultV1.Proofs.Create
