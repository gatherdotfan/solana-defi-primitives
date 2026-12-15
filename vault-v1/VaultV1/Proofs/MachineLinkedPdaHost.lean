import VaultV1.Proofs.MachinePdaNamespaceVisibility
import VaultV1.Proofs.MachineSyscallInventory
import VaultV1.Proofs.SourceLinkedCpiInput

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineLinkedPdaHost
open ArtifactMachine

/-- Every reached PDA call under a bounded authentic serialized transaction
has a compiler-spill host frame. The proof classifies the exact compiled call
site and uses its live seed descriptors; it does not require source/IR memory
identity. -/
theorem reached_frame (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
      f fc depth saved (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
      ir.mem machMem) :
    SpillFrame
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
      (fun m => solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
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
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat ≤ ACC_MEM_LO.toNat
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  rcases MachineSyscallInventory.reached_pda_args_shape reach with first | custody | vault
  · subst args
    have frame := MachinePdaNamespaceVisibility.first_host_frame
      layout headroom room below reach machMem rv post env'
      (by simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
    simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame
  · subst args
    have frame := MachinePdaNamespaceVisibility.custody_host_frame
      layout headroom room below reach machMem rv post env'
      (by simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
    simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame
  · subst args
    have frame := MachinePdaNamespaceVisibility.vault_host_frame
      layout headroom room below reach machMem rv post env'
      (by simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
    simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame

end VaultV1.Proofs.MachineLinkedPdaHost
