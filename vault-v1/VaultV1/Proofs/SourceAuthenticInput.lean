import VaultV1.Proofs.SourceEntrypointComplete
import VaultV1.Proofs.MachineSdkInput
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAuthenticInput

/-- Full extracted-source behavior on the SDK's authentic machine stack for
every bounded, well-serialized transaction; account count, instruction bytes,
policy, funding and host response are unrestricted here. -/
theorem all_outcomes (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (specs : List SerializedAccSpec)
    (ixLen : UInt64)
    (layout : ValidSerializedInput (serializeTx c metas signers ix programId)
      ACC_MEM_LO specs ixLen) :
    let s := MachineSdkInput.stackAdjusted c metas signers ix programId
    let x := MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId
    (∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).1
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).2) ∨
    ∃ error t, entrypoint ACC_MEM_LO s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source x) .trapped := by
  have room : 448 < (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat := by
    change 448 < LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat < ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat < ACC_MEM_LO.toNat
    decide
  have aligned : (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat % 8 = 0 := by
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.2
  exact SourceEntrypointComplete.all_observations
    (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId)
    (MachineSdkInput.stackAdjusted c metas signers ix programId) specs ixLen
    (MachineSdkInput.represents ACC_MEM_LO c metas signers ix programId)
    (MachineSdkInput.preserves_layout ACC_MEM_LO c metas signers ix programId specs ixLen layout)
    room below aligned

/-- Successful public calls on the authentic SDK input never take the
extracted-source trap branch. -/
theorem successful (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (specs : List SerializedAccSpec)
    (ixLen : UInt64) (t : SvmState)
    (layout : ValidSerializedInput (serializeTx c metas signers ix programId)
      ACC_MEM_LO specs ixLen)
    (run : entrypoint ACC_MEM_LO (MachineSdkInput.stackAdjusted c metas signers ix programId) = .ok () t) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId) y ∧
      EntrypointSemantics.OutputRep
        (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId) y 0 t := by
  have room : 448 < (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat := by
    change 448 < LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat < ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat < ACC_MEM_LO.toNat
    decide
  have aligned : (MachineSdkInput.stackAdjusted c metas signers ix programId).stackSp.toNat % 8 = 0 := by
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.2
  exact SourceEntrypointComplete.successful
    (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId)
    (MachineSdkInput.stackAdjusted c metas signers ix programId) t specs ixLen
    (MachineSdkInput.represents ACC_MEM_LO c metas signers ix programId)
    (MachineSdkInput.preserves_layout ACC_MEM_LO c metas signers ix programId specs ixLen layout)
    room below aligned run

/-- Agave's bounded transaction model supplies serialization validity directly;
the caller does not assume a layout or choose an instruction/account shape. -/
theorem bounded_outcomes (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) :
    let s := MachineSdkInput.stackAdjusted c metas signers ix programId
    let x := MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId
    (∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).1
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).2) ∨
    ∃ error t, entrypoint ACC_MEM_LO s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source x) .trapped :=
  all_outcomes c metas signers ix programId (txAccSpecs c metas signers)
    (UInt64.ofNat ix.size) (serializeTx_valid_input_of_bounds c metas signers ix programId bounds)

/-- Every successful bounded SDK transaction has a matching extracted source
halt and exact externally observable result, without a supplied layout fact. -/
theorem bounded_successful (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (t : SvmState)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : entrypoint ACC_MEM_LO (MachineSdkInput.stackAdjusted c metas signers ix programId) = .ok () t) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId) y ∧
      EntrypointSemantics.OutputRep
        (MachineSdkInput.observed ACC_MEM_LO c metas signers ix programId) y 0 t :=
  successful c metas signers ix programId (txAccSpecs c metas signers)
    (UInt64.ofNat ix.size) t
    (serializeTx_valid_input_of_bounds c metas signers ix programId bounds) run

end VaultV1.Proofs.SourceAuthenticInput
