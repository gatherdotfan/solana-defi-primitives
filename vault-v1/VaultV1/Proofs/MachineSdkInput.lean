import VaultV1.Proofs.MachineRuntimeFrame
import VaultV1.Proofs.Create
import LeanSVM.Compiler.EntrypointSemantics

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.EntrypointSemantics
open LowerObservation ProgramRefinement ProgramBlockRefinement ProgramEndToEnd CertifiedAdmissibility
open LowerProofs CompileProofs
namespace VaultV1.Proofs.MachineSdkInput
open MachineFrameGeometry ArtifactMachine

/-- SDK transaction model with the pinned machine entry stack pointer. This
preserves serialized account bytes; it is not an Agave full-buffer identity. -/
def stackAdjusted (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) : SvmState :=
  { serializeTx c metas signers ix programId with
      stackSp := LowerStackAlloc.framePointer }

def observed (ptr : Ptr) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey) : Input :=
  Input.ofSvmState ptr (stackAdjusted c metas signers ix programId)
    LowerStackAlloc.framePointer 0 (privateRegion LowerStackAlloc.framePointer)

/-- Exact compiler source-input representation for the adjusted SDK state. -/
theorem represents (ptr : Ptr) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey) :
    InputRep (observed ptr c metas signers ix programId)
      (stackAdjusted c metas signers ix programId) := by
  exact InputRep.ofSvmState ptr (stackAdjusted c metas signers ix programId) 0
    (privateRegion LowerStackAlloc.framePointer)

theorem preserves_layout (ptr : Ptr) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput (serializeTx c metas signers ix programId) ptr specs ixLen) :
    ValidSerializedInput (stackAdjusted c metas signers ix programId) ptr specs ixLen :=
  Create.serialized_stack_update layout

/-- The complete SDK runtime frame field holds for all reachable optimized
locations under this concrete input construction. -/
theorem reached_frame (ptr : Ptr) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location}
    {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts
      (observed ptr c metas signers ix programId) f fc depth saved loc ir env) :
    ir.stackPtr = (observed ptr c metas signers ix programId).initStackSp +
      4096 * UInt64.ofNat depth ∧
    depth < maxCallDepth ∧
    (observed ptr c metas signers ix programId).initStackSp.toNat +
      4096 * depth < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      (observed ptr c metas signers ix programId).privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a,
      inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a) := by
  have g := MachineRuntimeFrame.authentic_stack_geometry
  exact MachineRuntimeFrame.reached_runtime_frame reach rfl g.1 g.2.1 g.2.2.1 g.2.2.2.1

/-- All nonrecursive runtime admissibility fields hold for this concrete SDK
input. The remaining fields are actual reached memory accesses and host calls. -/
theorem runtime_base (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey) :
    let x := observed ACC_MEM_LO c metas signers ix programId
    x.initStackSp.toNat % 8 = 0 ∧
    STACK_MEM_LO.toNat + fcTotal entryCert ≤ x.initStackSp.toNat ∧
    x.initStackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    4096 ≤ x.initStackSp.toNat ∧
    ACC_MEM_LO.toNat ≤ x.ptr.toNat ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a) ∧
    RodataMirror x.initMem x.rodataBase program.rodata := by
  dsimp only
  obtain ⟨room, _, low, high, below, aligned⟩ :=
    MachineRuntimeFrame.authentic_stack_geometry
  refine ⟨aligned, ?_, ?_, room, ?_, ?_, MachineRuntimeFrame.reached_rodata_mirror _⟩
  · change STACK_MEM_LO.toNat + fcTotal entryCert ≤ LowerStackAlloc.framePointer.toNat
    rw [ArtifactMachine.entry_geometry.2.1]
    exact low
  · change LowerStackAlloc.framePointer.toNat ≤ STACK_MEM_HI.toNat
    exact Nat.le_trans (Nat.le_add_right _ 4096) high
  · change ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat
    exact Nat.le_refl _
  · have room568 : 568 ≤ LowerStackAlloc.framePointer.toNat := by omega
    exact MachineRuntimeFrame.reached_account_visible _ rfl room568 below

end VaultV1.Proofs.MachineSdkInput
