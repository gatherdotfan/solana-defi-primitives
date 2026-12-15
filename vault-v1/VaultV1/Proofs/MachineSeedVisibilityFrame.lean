import VaultV1.Proofs.MachinePdaNamespaceVisibility
import VaultV1.Proofs.MachineCpiDescriptorReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineSeedVisibilityFrame
open MachineFrameGeometry MachinePdaDescriptors

/-- A seed-table byte frame preserves each decoded descriptor word. -/
theorem word (sp : UInt64) (room : 568 ≤ sp.toNat) (n : Nat) (fits : n ≤ 48)
    (s t : SvmState) (frame : ∀ a, Buffer (sp - 256) n a → t.mem a = s.mem a)
    (off : Nat) (within : off + 8 ≤ n) :
    t.readU64 (sp - 256 + UInt64.ofNat off) = s.readU64 (sp - 256 + UInt64.ofNat off) := by
  have base : (sp - 256).toNat = sp.toNat - 256 := by
    simpa using MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
  have addr : (sp - 256 + UInt64.ofNat off).toNat = sp.toNat - 256 + off :=
    MachineWriteInfoExecution.stack_byte_nat sp room 256 off (by decide) (by omega)
  apply readU64_eq_of_memEqRange (by rw [addr]; have := sp.toNat_lt; omega)
  intro a inside
  apply frame
  change (sp - 256).toNat ≤ a.toNat ∧ a.toNat < (sp - 256).toNat + n
  change (sp - 256 + UInt64.ofNat off).toNat ≤ a.toNat ∧
    a.toNat < (sp - 256 + UInt64.ofNat off).toNat + 8 at inside
  rw [addr] at inside
  rw [base]
  omega

/-- Seed references are determined by descriptor words, independently of host
metadata or the actual values of the referenced bytes. -/
theorem two (sp : UInt64) (room : 568 ≤ sp.toNat) (s t : SvmState)
    (frame : ∀ a, Buffer (sp - 256) 32 a → t.mem a = s.mem a)
    (visible : RefBytesVisible (privateRegion sp) s (sp - 256) 2) :
    RefBytesVisible (privateRegion sp) t (sp - 256) 2 := by
  have w := word sp room 32 (by decide) s t frame
  simp only [RefBytesVisible, UInt64.add_assoc, UInt64.reduceAdd] at visible ⊢
  have first : t.readU64 (sp - 256) = s.readU64 (sp - 256) := by simpa using w 0 (by decide)
  have w8 := w 8 (by decide)
  simp only [UInt64.reduceOfNat] at w8
  have w16 := w 16 (by decide)
  simp only [UInt64.reduceOfNat] at w16
  have w24 := w 24 (by decide)
  simp only [UInt64.reduceOfNat] at w24
  rw [first, w8, w16, w24]
  exact visible

theorem three (sp : UInt64) (room : 568 ≤ sp.toNat) (s t : SvmState)
    (frame : ∀ a, Buffer (sp - 256) 48 a → t.mem a = s.mem a)
    (visible : RefBytesVisible (privateRegion sp) s (sp - 256) 3) :
    RefBytesVisible (privateRegion sp) t (sp - 256) 3 := by
  have w := word sp room 48 (by decide) s t frame
  simp only [RefBytesVisible, UInt64.add_assoc, UInt64.reduceAdd] at visible ⊢
  have first : t.readU64 (sp - 256) = s.readU64 (sp - 256) := by simpa using w 0 (by decide)
  have w8 := w 8 (by decide)
  simp only [UInt64.reduceOfNat] at w8
  have w16 := w 16 (by decide)
  simp only [UInt64.reduceOfNat] at w16
  have w24 := w 24 (by decide)
  simp only [UInt64.reduceOfNat] at w24
  have w32 := w 32 (by decide)
  simp only [UInt64.reduceOfNat] at w32
  have w40 := w 40 (by decide)
  simp only [UInt64.reduceOfNat] at w40
  rw [first, w8, w16, w24, w32, w40]
  exact visible

/-- Descriptor addresses themselves are all in the public source workspace. -/
theorem slices (sp : UInt64) (room : 568 ≤ sp.toNat) (s : SvmState)
    (references : RefBytesVisible (privateRegion sp) s (sp - 256) 3) :
    SlicesVisible (privateRegion sp) s (sp - 256) 3 := by
  have descriptors := workspace_descriptors sp room 192 3 (by decide)
  have address : sp - 448 + UInt64.ofNat 192 = sp - 256 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  rw [address] at descriptors
  exact slices_of_parts _ _ _ _ descriptors references

end VaultV1.Proofs.MachineSeedVisibilityFrame
