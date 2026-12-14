import VaultV1.Proofs.ArtifactMachine
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.LowerHelperABI

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement ProgramEndToEnd LowerObservation
open LowerSyscallFraming LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.MachineFrameGeometry
open ArtifactMachine

/-- The only nonempty private spill region in the actual artifact. -/
def privateRegion (sp : UInt64) : UInt64 → Prop := inFrameSpill sp 448 568

theorem helper_spill_empty (fc : FuncCert) (member : fc ∈ helperCerts) (sp a : UInt64) :
    ¬ inFrameSpill sp (fcBase fc) (fcTotal fc) a := by
  rw [(helper_geometry fc member).1, (helper_geometry fc member).2.1]
  exact empty_spill sp a

theorem entry_frame (x : Input) (room : 4096 ≤ x.initStackSp.toNat) :
    FrameAdmissible {x with privateRegion := privateRegion x.initStackSp}
      entryCert 0 [] x.initStackSp := by
  refine ⟨by simp, by decide, room, by simp; exact x.initStackSp.toNat_lt, ?_, by simp⟩
  intro a spill
  simpa only [privateRegion, entry_geometry.1, entry_geometry.2.1] using spill

/-- A helper has no private bytes and therefore cannot overlap a saved frame.
This is the depth-one frame case; reachability is a separate obligation. -/
theorem helper_frame (x : Input) (fc : FuncCert) (member : fc ∈ helperCerts)
    (room : 4096 ≤ x.initStackSp.toNat)
    (limit : x.initStackSp.toNat + 4096 < 2 ^ 64) (saved : List (UInt64 × Nat × Nat)) :
    FrameAdmissible {x with privateRegion := privateRegion x.initStackSp}
      fc 1 saved (x.initStackSp + 4096) := by
  refine ⟨by simp, by decide, room, by simpa using limit, ?_, ?_⟩
  · intro a spill
    exact False.elim (helper_spill_empty fc member _ a spill)
  · intro frame present a spill
    exact False.elim (helper_spill_empty fc member _ a spill)

theorem ofInt_nat (n : Nat) : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.ofInt, UInt64.toNat_ofNat']
  change ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 64 = n % 2 ^ 64
  rw [← Int.natCast_emod]
  change (n % 2 ^ 64) % 2 ^ 64 = n % 2 ^ 64
  exact Nat.mod_mod _ _

/-- Exact address bounds of every byte in the actual 120-byte spill interval. -/
theorem private_bounds (sp a : UInt64) (room : 568 ≤ sp.toNat)
    (spill : privateRegion sp a) : sp.toNat - 568 ≤ a.toNat ∧ a.toNat < sp.toNat - 448 := by
  obtain ⟨off, k, lo, hi, size, address⟩ := spill
  let n : Nat := (-off.toInt - (k : Int)).toNat
  have range : 449 ≤ n ∧ n ≤ 568 := by dsimp [n]; omega
  have signed : off.toInt + (k : Int) = -(n : Int) := by dsimp [n]; omega
  have offset : signExt16 off + UInt64.ofNat k = -UInt64.ofNat n := by
    rw [LowerHelperABI.signExt16_ofInt, ← ofInt_nat k, ← UInt64.ofInt_add,
      signed, UInt64.ofInt_neg, ofInt_nat]
  have exactAddress : a = sp - UInt64.ofNat n := by
    rw [address, UInt64.add_assoc, offset, UInt64.sub_eq_add_neg]
  have nn : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [exactAddress, UInt64.toNat_sub_of_le sp (UInt64.ofNat n)
    (UInt64.le_iff_toNat_le.mpr (by rw [nn]; omega)), nn]
  omega

/-- Runtime account memory is disjoint from every actual entry spill byte. -/
theorem account_visible (sp a : UInt64) (room : 568 ≤ sp.toNat)
    (below : sp.toNat ≤ ACC_MEM_LO.toNat) (account : ACC_MEM_LO.toNat ≤ a.toNat) :
    ¬ privateRegion sp a := by
  intro spill
  have bounds := private_bounds sp a room spill
  omega

/-- Every sub-buffer of the actual 448-byte source workspace stays above the
private spill interval, with a nonwrapping endpoint. This covers the Rent,
Squads and initialization regions without assuming a syscall outcome. -/
theorem workspace_buffer (sp : UInt64) (room : 568 ≤ sp.toNat)
    (offset length : Nat) (fits : offset + length ≤ 448) :
    (sp - 448 + UInt64.ofNat offset).toNat + length ≤ sp.toNat ∧
    BufferSeparated (sp - 448 + UInt64.ofNat offset) length (privateRegion sp) := by
  have sub : (sp - 448).toNat = sp.toNat - 448 := by
    rw [UInt64.toNat_sub_of_le sp 448 (UInt64.le_iff_toNat_le.mpr (by change 448 ≤ sp.toNat; omega))]
    rfl
  have off : (UInt64.ofNat offset).toNat = offset := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have pointer : (sp - 448 + UInt64.ofNat offset).toNat = sp.toNat - 448 + offset := by
    rw [UInt64.toNat_add, sub, off, Nat.mod_eq_of_lt]
    have bound := sp.toNat_lt
    omega
  constructor
  · rw [pointer]; omega
  · intro a inside spill
    have bound := private_bounds sp a room spill
    change (sp - 448 + UInt64.ofNat offset).toNat ≤ a.toNat ∧ _ at inside
    rw [pointer] at inside
    omega

/-- Read-only program data below the frame cannot alias compiler spills. -/
theorem below_visible (sp a : UInt64) (room : 568 ≤ sp.toNat)
    (below : a.toNat < sp.toNat - 568) : ¬ privateRegion sp a := by
  intro spill
  have bounds := private_bounds sp a room spill
  omega

end VaultV1.Proofs.MachineFrameGeometry
