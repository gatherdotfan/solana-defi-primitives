import VaultV1.Proofs.MachinePdaCpiArgs
import VaultV1.Proofs.MachineCpiSite
import VaultV1.Proofs.MachineCpiHost
import VaultV1.Proofs.MachinePdaLocalLengths

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramBlockRefinement ProgramCallRefinement
open CompileProofs LowerProofs CertifiedAdmissibility
open LeanSVM.Compiler.Proofs
namespace VaultV1.Proofs.MachineCpiReach
open ArtifactMachine MachineFrameGeometry

/-- Both reached native CPI sites marshal exactly one account-info record in
the instruction header. This word is written after the helper call, so its
value follows from the executed optimized instructions themselves. -/
theorem reached_instruction_account_count {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 152) .b8 = 1 := by
  have checked : MachinePdaLocalLengths.certified (-152)
      "sol_invoke_signed_c" #[557,570,17,561,17] 1 = true := by
    decide +kernel
  have h := MachinePdaLocalLengths.reached_site checked reach
  simpa only [show signExt16 (-152) = -(152 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using h

theorem reached_instruction_account_count_any {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 152) .b8 = 1 := by
  obtain ⟨needs, req, _⟩ := MachineRegisterSites.reached_requirements reach
  change (if args == #[557,570,17,561,17] then some
    [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1),
      .stackBase 561 (-16)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[557,570,17,561,17] := eq_of_beq same
    subst args
    exact reached_instruction_account_count reach
  · cases req

/-- At either reached native CPI site, the exact instruction record and sole
AccountInfo descriptor lie in the actual 448-byte source workspace. Their
visibility follows from live call arguments and does not assume source/IR
memory equality or valid nested pointers. -/
theorem reached_outer {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {depth : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat) :
    let a := evalCallArgs ir args
    CompilerCpiDecoding.InstructionVisible (privateRegion x.initStackSp) a.1 ∧
      CompilerCpiDecoding.InfosVisible (privateRegion x.initStackSp) a.2.1
        a.2.2.1.toNat := by
  have argsEq := MachinePdaCpiArgs.reached_cpi_args reach
  dsimp only
  rw [argsEq]
  have instructionAddress : x.initStackSp - 168 =
      x.initStackSp - 448 + UInt64.ofNat 280 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.reduceOfNat]
    congr 1
  have infoAddress : x.initStackSp - 112 =
      x.initStackSp - 448 + UInt64.ofNat 336 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.reduceOfNat]
    congr 1
  constructor
  · rw [instructionAddress]
    exact MachineCpiVisibility.instruction_of_offsets _ _
      (MachineCpiVisibility.workspace_offsets x.initStackSp room 280 40 (by decide))
  · rw [infoAddress]
    exact ⟨MachineCpiVisibility.info_of_offsets _ _
      (MachineCpiVisibility.workspace_offsets x.initStackSp room 336 56 (by decide)), trivial⟩

/-- Reached CPI framing at the exact optimized argument tuple. The remaining
premise identifies the reached IR memory and metadata with the source site. -/
theorem reached_cpi_frame {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {depth : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (s : SvmState) (siteMem : ir.mem = s.mem) (siteMeta : env = s.toMeta)
    (footprint : MachineCpiSite.Footprint x.initStackSp s (x.initStackSp - 448 + 280))
    (host : MachineCpiHost.NativeHost s)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  have argsEq := MachinePdaCpiArgs.reached_cpi_source_args reach
  rw [siteMem] at agree
  rw [argsEq, siteMem, siteMeta]
  exact MachineCpiSite.spill_frame x.initStackSp (x.initStackSp - 448 + 280)
    s machMem footprint host.native host.baseline host.linked host.returns
    agree rv post env'

/-- The native CPI frame is reduced to its live nested pointers, write windows,
and host provenance. The two outer record spans are already proved from
reachability and the source workspace geometry. -/
theorem reached_cpi_frame_of_live {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (privileges : CompilerCpiPrivileges.Visible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env)
      (Create.invocation (SvmState.ofMemMeta ir.mem env)
        (x.initStackSp - 448 + 280)))
    (windows : CompilerCpiWindows.Visible (privateRegion x.initStackSp)
      (Create.invocation (SvmState.ofMemMeta ir.mem env)
        (x.initStackSp - 448 + 280)))
    (inputs : CompilerNativeCpi.Inputs (privateRegion x.initStackSp)
      (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env)
      (Create.invocation (SvmState.ofMemMeta ir.mem env)
        (x.initStackSp - 448 + 280)))
    (host : MachineCpiHost.NativeHost (SvmState.ofMemMeta ir.mem env))
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_invoke_signed_c"
        (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  let s := SvmState.ofMemMeta ir.mem env
  let buffer := x.initStackSp - 448 + 280
  have outer := reached_outer reach room
  dsimp only at outer
  rw [MachinePdaCpiArgs.reached_cpi_args reach] at outer
  have address : buffer = x.initStackSp - 168 := by
    simp only [buffer, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have footprint : MachineCpiSite.Footprint x.initStackSp s buffer := by
    refine ⟨?_, ?_, privileges, windows, inputs⟩
    · simpa only [address] using outer.1
    · simpa only [address, UInt64.reduceToNat,
        show x.initStackSp - 168 + 56 = x.initStackSp - 112 by
          simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
          congr 1] using outer.2
  exact reached_cpi_frame reach s rfl (SvmState.toMeta_ofMemMeta ir.mem env)
    footprint host machMem rv post env' agree

end VaultV1.Proofs.MachineCpiReach
