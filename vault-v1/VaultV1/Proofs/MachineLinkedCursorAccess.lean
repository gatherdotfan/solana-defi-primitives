import VaultV1.Proofs.MachineCursorCallRegions

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineLinkedCursorAccess
open ArtifactMachine

/-- Both actual cursor-helper loads avoid compiler spills for every reachable
linked-CPI transaction with bounded authentic serialization. Their argument
provenance is derived from the traversal and guarded parser chains. -/
theorem reached_access (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {st : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
      f fc 1 saved (.stmts (st :: rest)) ir env)
    (name : f.name = MachineCursorPersistence.cursorName) :
    stmtMemDisjointFromSpills
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
      ir st := by
  let x := SourceLinkedCpiInput.observed c metas signers ix programId handler linked
  have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers
    ix programId handler linked bounds
  have adjustedLayout := Create.serialized_stack_update
    (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
  have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by
    exact validSerializedInput_of_mem_eq
      (s0 := SourceLinkedCpiInput.adjusted c metas signers ix programId handler linked)
      (s1 := ({mem := x.initMem} : SvmState))
      (by rfl) adjustedLayout
  have count : metas.length ≤ MAX_TX_ACCOUNTS := by
    simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
  have headroom := MachineWideHeadroom.authentic c metas signers bounded count
  have calls : MachineCursorPersistence.CallRegions x :=
    MachineCursorCallRegions.call_regions layout headroom
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat ≤ ACC_MEM_LO.toNat
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have safe := MachineCursorPersistence.reached_access calls reach name rfl room below
  simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using safe

end VaultV1.Proofs.MachineLinkedCursorAccess
