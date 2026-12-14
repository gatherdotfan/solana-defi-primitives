import VaultV1.Proofs.MachinePdaCpiArgs
import VaultV1.Proofs.CompilerSpillFrame
import VaultV1.Proofs.MachineCpiVisibility

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open ProgramRefinement ProgramCallRefinement CompileProofs LowerProofs
open VaultV1.Proofs.MachineFrameGeometry
namespace VaultV1.Proofs.MachinePdaHost
open ArtifactMachine MachinePdaCpiArgs CertifiedAdmissibility
open MachineCpiVisibility

private theorem offset_address (sp : UInt64) (off rem : Nat)
    (constant : -(448 : UInt64) + UInt64.ofNat off = -UInt64.ofNat rem) :
    sp - 448 + UInt64.ofNat off = sp - UInt64.ofNat rem := by
  simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc] using
    congrArg (fun t : UInt64 => sp + t) constant

theorem workspace_output (sp : UInt64) (room : 568 ≤ sp.toNat) (outOff bpOff : Nat)
    (outFits : outOff + 32 ≤ 448) (bpFits : bpOff + 1 ≤ 448) :
    (sp - 448 + UInt64.ofNat outOff).toNat + 32 ≤ 2 ^ 64 ∧
    BufferSeparated (sp - 448 + UInt64.ofNat outOff) 32 (privateRegion sp) ∧
    ¬ privateRegion sp (sp - 448 + UInt64.ofNat bpOff) := by
  have output := workspace_buffer sp room outOff 32 outFits
  have bump := workspace_buffer sp room bpOff 1 bpFits
  refine ⟨by have large := sp.toNat_lt; omega, output.2, ?_⟩
  apply bump.2
  simp only [Buffer]
  omega

theorem squads_output (sp : UInt64) (room : 568 ≤ sp.toNat) :
    (sp - 304).toNat + 32 ≤ 2 ^ 64 ∧
    BufferSeparated (sp - 304) 32 (privateRegion sp) ∧
    ¬ privateRegion sp (sp - 375) := by
  have g := workspace_output sp room 144 73 (by decide) (by decide)
  have out := offset_address sp 144 304 (by decide)
  have bp := offset_address sp 73 375 (by decide)
  have out' : sp - 448 + 144 = sp - 304 := by simpa only [UInt64.reduceOfNat] using out
  have bp' : sp - 448 + 73 = sp - 375 := by simpa only [UInt64.reduceOfNat] using bp
  simpa only [UInt64.reduceOfNat, out', bp'] using g

theorem vault_output (sp : UInt64) (room : 568 ≤ sp.toNat) :
    (sp - 208).toNat + 32 ≤ 2 ^ 64 ∧
    BufferSeparated (sp - 208) 32 (privateRegion sp) ∧
    ¬ privateRegion sp (sp - 176) := by
  have g := workspace_output sp room 240 272 (by decide) (by decide)
  have out := offset_address sp 240 208 (by decide)
  have bp := offset_address sp 272 176 (by decide)
  have out' : sp - 448 + 240 = sp - 208 := by simpa only [UInt64.reduceOfNat] using out
  have bp' : sp - 448 + 272 = sp - 176 := by simpa only [UInt64.reduceOfNat] using bp
  simpa only [UInt64.reduceOfNat, out', bp'] using g

/-- All operationally reached PDA outputs and bump bytes lie in the actual
source workspace and outside the compiler-private spill interval. -/
theorem reached_output {x : LowerObservation.Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat) :
    let a := evalCallArgs ir args
    a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧
    BufferSeparated a.2.2.2.1 32 (privateRegion x.initStackSp) ∧
    ¬ privateRegion x.initStackSp a.2.2.2.2 := by
  dsimp only
  rcases reached_pda_args reach with h | h | h
  · rw [h]
    exact squads_output x.initStackSp room
  · rw [h]
    exact squads_output x.initStackSp room
  · rw [h]
    exact vault_output x.initStackSp room

/-- The two Squads policy PDA calls use an entirely visible workspace key.
The Vault PDA call uses a parsed program-key pointer whose account-region
provenance remains a separate reached-input obligation. -/
theorem reached_program_key_visible {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {depth : Nat} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg} {args : Array VReg}
    {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (dynamicAbove : ACC_MEM_LO.toNat ≤ (ir.vregs 212).toNat)
    (dynamicBound : (ir.vregs 212).toNat + 32 ≤ 2 ^ 64) :
    BytesVisible (privateRegion x.initStackSp) (evalCallArgs ir args).2.2.1 32 := by
  have workspace : BytesVisible (privateRegion x.initStackSp) (x.initStackSp - 424) 32 := by
    have offsets := workspace_offsets x.initStackSp room 24 32 (by decide)
    have addr := offset_address x.initStackSp 24 424 (by decide)
    apply bytes_of_offsets
    intro off inside
    have result := offsets off inside
    rw [addr] at result
    simpa only [UInt64.reduceOfNat] using result
  rcases reached_pda_args reach with h | h | h
  · rw [h]
    exact workspace
  · rw [h]
    exact workspace
  · rw [h]
    exact bytes_of_offsets _ _ _
      (account_offsets x.initStackSp (ir.vregs 212) 32 room stackLow dynamicAbove dynamicBound)

/-- Reached PDA host agreement and spill preservation. Descriptor, seed-byte,
and program-key visibility remain explicit premises pending source-to-IR
provenance for the three exact call layouts. No syscall result is assumed. -/
theorem reached_pda_spill_frame {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {depth : Nat} {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (p n pid out bp : UInt64) (argsEq : evalCallArgs ir args = (p,n,pid,out,bp))
    (machMem : Memory) (rv : UInt64) (post : Memory) (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem)
    (seedsVisible : SlicesVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) p n.toNat)
    (programVisible : BytesVisible (privateRegion x.initStackSp) pid 32) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address" (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  have geometry := reached_output reach room
  dsimp only at geometry
  rw [argsEq] at geometry
  have sf := CompilerSpillFrame.pda_spill_frame
    (privateRegion x.initStackSp) (privateRegion x.initStackSp)
    p n pid out bp ir.mem machMem env rv post env'
    agree seedsVisible programVisible geometry.1 geometry.2.1 geometry.2.2
  simpa only [argsEq] using sf

end VaultV1.Proofs.MachinePdaHost
