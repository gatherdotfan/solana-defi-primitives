import VaultV1.Proofs.MachineReach
import LeanSVM.Compiler.LowerStackAlloc

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement ProgramEndToEnd LowerObservation
open LowerProofs CompileProofs CertifiedAdmissibility
open LeanSVM.Verify
namespace VaultV1.Proofs.MachineRuntimeFrame
open ArtifactMachine MachineFrameGeometry

/-- The pinned sBPF entry stack pointer fits the actual source workspace,
compiler spill frame, depth-one helper frame and virtual stack region. -/
theorem authentic_stack_geometry :
    4096 ≤ LowerStackAlloc.framePointer.toNat ∧
    LowerStackAlloc.framePointer.toNat + 4096 < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + 568 ≤ LowerStackAlloc.framePointer.toNat ∧
    LowerStackAlloc.framePointer.toNat + 4096 ≤ STACK_MEM_HI.toNat ∧
    LowerStackAlloc.framePointer.toNat ≤ ACC_MEM_LO.toNat ∧
    LowerStackAlloc.framePointer.toNat % 8 = 0 := by decide

/-- The strict compiler emitted no immutable data pool for this program. -/
theorem rodata_empty : program.rodata.size = 0 := by decide +kernel

/-- The runtime read-only data mirror field is vacuous for the actual artifact. -/
theorem reached_rodata_mirror (x : Input) :
    RodataMirror x.initMem x.rodataBase program.rodata := by
  intro k hk
  rw [rodata_empty] at hk
  omega

/-- Runtime account memory is disjoint from the exact entry spill interval. -/
theorem reached_account_visible (x : Input)
    (privateEq : x.privateRegion = privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat) :
    ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a := by
  intro a above
  rw [privateEq]
  exact account_visible x.initStackSp a room below above

/-- Full SDK runtime frame field, derived from actual reachability and entry
stack bounds. The source input must identify the exact compiler spill region. -/
theorem reached_runtime_frame {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env)
    (privateEq : x.privateRegion = privateRegion x.initStackSp)
    (room : 4096 ≤ x.initStackSp.toNat)
    (limit : x.initStackSp.toNat + 4096 < 2 ^ 64)
    (low : STACK_MEM_LO.toNat + 568 ≤ x.initStackSp.toNat)
    (high : x.initStackSp.toNat + 4096 ≤ STACK_MEM_HI.toNat) :
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat depth ∧
    depth < maxCallDepth ∧ x.initStackSp.toNat + 4096 * depth < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a) := by
  have frame := MachineReach.reached_frame room limit reach
  have basic : FrameAdmissible x fc depth saved ir.stackPtr := by
    simpa [FrameAdmissible, privateEq] using frame
  obtain ⟨stack, callDepth, _, noWrap, spill, savedSpill⟩ := basic
  have bounds : STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
      ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat := by
    rcases MachineReach.shape reach with ⟨_, cert, dZero, _, pointer⟩ |
      ⟨_, cert, dOne, _, pointer, _⟩
    · subst fc
      constructor
      · simpa only [pointer, entry_geometry.2.1] using low
      · rw [pointer]
        omega
    · have helperTotal : fcTotal fc = 0 := (helper_geometry fc cert).2.1
      have pointerNat : (x.initStackSp + 4096).toNat = x.initStackSp.toNat + 4096 := by
        change (x.initStackSp + UInt64.ofNat 4096).toNat = x.initStackSp.toNat + 4096
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        omega
      constructor
      · rw [pointer, helperTotal, Nat.add_zero, pointerNat]
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) low) (Nat.le_add_right _ _)
      · rw [pointer, pointerNat]
        exact high
  exact ⟨stack, callDepth, noWrap, bounds.1, bounds.2, spill, savedSpill⟩

end VaultV1.Proofs.MachineRuntimeFrame
