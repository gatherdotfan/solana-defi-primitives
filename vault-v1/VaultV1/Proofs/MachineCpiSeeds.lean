import VaultV1.Proofs.MachineCpiReadFootprint
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiSeeds
open Create MachineFrameGeometry MachineCpiVisibility MachineCpiInputs

private theorem initializer_offsets (sp buf : Ptr) (room : 568 ≤ sp.toNat)
    (address : buf = sp - 448 + 184) (offset n : Nat) (fits : offset + n ≤ 264) :
    ∀ off : Nat, off < n → ¬ privateRegion sp (buf + UInt64.ofNat offset + UInt64.ofNat off) := by
  have h := workspace_offsets sp room (184 + offset) n (by omega)
  rw [address]
  simpa only [UInt64.add_assoc, UInt64.ofNat_add, UInt64.reduceOfNat] using h

/-- The three actual seed descriptors refer only to source workspace and the
original authenticated recipient key. The referenced bytes need not equal
between executions to prove that none is a compiler spill byte. -/
theorem from_descriptors (sp buf recipient : Ptr) (s : SvmState)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (descriptors : s.readU64 (buf + 8) = buf ∧ s.readU64 (buf + 16) = 8 ∧
      s.readU64 (buf + 24) = AccountView.keyPtr recipient ∧ s.readU64 (buf + 32) = 32 ∧
      s.readU64 (buf + 40) = buf + 88 ∧ s.readU64 (buf + 48) = 1) :
    SlicesVisible (privateRegion sp) s (buf + 8) 3 := by
  obtain ⟨p0, n0, p1, n1, p2, n2⟩ := descriptors
  simp only [SlicesVisible, UInt64.add_assoc, UInt64.reduceAdd, p0, n0, p1, n1, p2, n2,
    UInt64.reduceToNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 8 8 (by decide))
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 16 8 (by decide))
  · exact bytes_of_offsets _ _ _ (by simpa only [UInt64.reduceOfNat, UInt64.add_zero] using initializer_offsets sp buf room address 0 8 (by decide))
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 24 8 (by decide))
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 32 8 (by decide))
  · exact bytes_of_offsets _ _ _ (account_offsets sp _ 32 room stackLow recipientAbove recipientBound)
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 40 8 (by decide))
  · exact word_of_offsets _ _ (initializer_offsets sp buf room address 48 8 (by decide))
  · exact bytes_of_offsets _ _ _ (initializer_offsets sp buf room address 88 1 (by decide))

/-- Transport the six descriptor words through an actual lower-workspace frame.
This helper is used with concrete marshalling/native Allocate frame theorems. -/
theorem descriptor_frame (buf recipient : Ptr) (s t : SvmState)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (descriptors : s.readU64 (buf + 8) = buf ∧ s.readU64 (buf + 16) = 8 ∧
      s.readU64 (buf + 24) = AccountView.keyPtr recipient ∧ s.readU64 (buf + 32) = 32 ∧
      s.readU64 (buf + 40) = buf + 88 ∧ s.readU64 (buf + 48) = 1)
    (frame : ∀ x, inSpan buf 56 x → t.mem x = s.mem x) :
    t.readU64 (buf + 8) = buf ∧ t.readU64 (buf + 16) = 8 ∧
      t.readU64 (buf + 24) = AccountView.keyPtr recipient ∧ t.readU64 (buf + 32) = 32 ∧
      t.readU64 (buf + 40) = buf + 88 ∧ t.readU64 (buf + 48) = 1 := by
  have same (off : UInt64) (fits : off.toNat + 8 ≤ 56) :
      t.readU64 (buf + off) = s.readU64 (buf + off) := by
    have natOff : (buf + off).toNat = buf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    apply frame
    change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
    rw [natOff] at inside
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 56
    omega
  simpa only [same 8 (by decide), same 16 (by decide), same 24 (by decide),
    same 32 (by decide), same 40 (by decide), same 48 (by decide)] using descriptors

/-- Actual Allocate marshalling preserves the descriptor words produced by
actual PDA/seed preparation. This closes its nested input footprint. -/
theorem allocation (sp buf vault recipient system pid : Ptr) (s : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184) :
    SlicesVisible (privateRegion sp)
      (allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96))
      (buf + 8) 3 := by
  apply from_descriptors sp buf recipient _ room stackLow address g.recipientAbove g.recipientBound
  apply descriptor_frame buf recipient _ _ g.scratchBound
    (signing_descriptors buf s recipient digest bump length g.scratchBound)
  intro x inside
  have n96 : (buf + 96).toNat = buf.toNat + 96 := g.scratchOffset 96 (by decide)
  apply allocation_scratch_frame _ system vault (buf + 8) (buf + 96) x
    (by rw [n96]; have := g.scratchBound; omega)
  change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 56 at inside
  change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
  rw [n96]; omega

/-- After an actual successful native Allocate, the same actual descriptor
words survive into Assign. Only the earlier successful call is used, not an
assumed Assign result or assumed post-Allocate memory invariant. -/
theorem assignment (sp buf vault recipient system pid : Ptr) (s allocated : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (native : (signingState buf s recipient digest bump).cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient digest bump) = .ok () allocated) :
    SlicesVisible (privateRegion sp)
      (assignmentState allocated system vault pid (buf + 8) (buf + 96)) (buf + 8) 3 := by
  apply from_descriptors sp buf recipient _ room stackLow address g.recipientAbove g.recipientBound
  apply descriptor_frame buf recipient _ _ g.scratchBound
    (signing_descriptors buf s recipient digest bump length g.scratchBound)
  intro x inside
  have n96 : (buf + 96).toNat = buf.toNat + 96 := g.scratchOffset 96 (by decide)
  have v80 : (vault + 80).toNat = vault.toNat + 80 := g.vaultOffset 80 (by decide)
  have v88 : (vault + 88).toNat = vault.toNat + 88 := g.vaultOffset 88 (by decide)
  have below := g.scratchBelow
  have above := g.vaultAbove
  change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 56 at inside
  apply assignment_after_allocate_frame native g.init run x
  · change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]; omega
  · change ¬ ((vault + 72 + 8).toNat ≤ x.toNat ∧ x.toNat < (vault + 72 + 8).toNat + 8)
    simp only [UInt64.add_assoc, UInt64.reduceAdd, v80]; omega
  · change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144)
    rw [v88]; omega

end VaultV1.Proofs.MachineCpiSeeds
