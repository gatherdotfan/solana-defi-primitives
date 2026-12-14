import VaultV1.Proofs.CreateCpi

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Constructive native System Allocate transition, from the concrete instruction
and account facts. No successful call or desired post-state is a premise. The
separate Solana CPI admission/writeback layer remains to be composed. -/
theorem native_allocate_succeeds (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (system : isSystemProgInv mem inv) (length : inv.dataLen = 12)
    (opcode : memReadU32 mem inv.dataPtr = 8)
    (accounts : inv.infos = acc :: rest)
    (signer : cpiCalleeIsSigner mem inv 0 acc = true)
    (writable : cpiCalleeIsWritable mem inv 0 acc = true)
    (empty : acc.dataLen = 0) (owner : memIsZero32 mem acc.ownerPtr = true)
    (size : memReadU64 mem (inv.dataPtr + 4) = 144)
    (budget : inv.txDataAllocated.toNat + 144 ≤ MAX_TX_DATA_ALLOC.toNat) :
    defaultCpiHandler mem inv = (0,
      memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) 144)
        (acc.lamportsPtr + 8) 144) acc.dataPtr 144) := by
  have noWrap : inv.txDataAllocated.toNat + (144 : UInt64).toNat < 2 ^ 64 := by
    change inv.txDataAllocated.toNat + 144 < 2 ^ 64
    have upper : MAX_TX_DATA_ALLOC.toNat < 2 ^ 64 := UInt64.toNat_lt _
    omega
  have sum : (inv.txDataAllocated + 144).toNat = inv.txDataAllocated.toNat + 144 :=
    u64_add_toNat_noWrap noWrap
  have noOverflow : ¬ inv.txDataAllocated + 144 < inv.txDataAllocated := by
    simp only [UInt64.lt_iff_toNat_lt, sum]
    omega
  have withinBudget : ¬ inv.txDataAllocated + 144 > MAX_TX_DATA_ALLOC := by
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, sum]
    omega
  unfold defaultCpiHandler
  simp only [show ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true from system,
    length, opcode, accounts, signer, writable, empty, owner, size, noOverflow, withinBudget]
  rfl

/-- Constructive native System Assign transition for a new non-System owner.
The permission/zero-data checks are inputs; the exact copying effect is derived. -/
theorem native_assign_succeeds (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (system : isSystemProgInv mem inv) (length : inv.dataLen = 36)
    (opcode : memReadU32 mem inv.dataPtr = 1)
    (accounts : inv.infos = acc :: rest)
    (signer : cpiCalleeIsSigner mem inv 0 acc = true)
    (writable : cpiCalleeIsWritable mem inv 0 acc = true)
    (owner : memIsZero32 mem acc.ownerPtr = true)
    (zeroData : memAllZero mem acc.dataPtr acc.dataLen.toNat = true)
    (different : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = false) :
    defaultCpiHandler mem inv = (0, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32) := by
  unfold defaultCpiHandler
  simp only [show ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true from system,
    length, opcode, accounts, signer, writable, owner, zeroData, different]
  rfl

end VaultV1.Proofs.Create
