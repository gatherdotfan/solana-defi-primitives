import VaultV1.Proofs.MachineLinkedRuntimeBase
import VaultV1.Proofs.MachineLinkedPdaHost

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineLinkedHostFrontier
open ArtifactMachine

def remaining (sym : String) : Prop :=
  sym = "sol_invoke_signed_c"

/-- Both Rent calls and all three PDA calls satisfy the exact reached machine
host frame. Only the two native CPI calls remain. -/
theorem reached_or_remaining (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
      f fc depth saved (.stmts (.syscall dst sym args :: rest)) ir env)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
      ir.mem machMem) :
    remaining sym ∨
      SpillFrame
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env)
        ir.mem machMem rv post env' := by
  rcases MachineSyscallInventory.reached_symbol reach with rent | pda | cpi
  · subst sym
    right
    let x := SourceLinkedCpiInput.observed c metas signers ix programId handler linked
    have room : 568 ≤ x.initStackSp.toNat := by
      change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
      have g := MachineRuntimeFrame.authentic_stack_geometry
      omega
    have frame := MachineRentReach.reached_rent_spill_frame reach room
      machMem rv post env' (by
        simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
    simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame
  · subst sym
    right
    exact MachineLinkedPdaHost.reached_frame c metas signers ix programId
      handler linked bounds bounded reach machMem rv post env' agree
  · exact Or.inl cpi

end VaultV1.Proofs.MachineLinkedHostFrontier
