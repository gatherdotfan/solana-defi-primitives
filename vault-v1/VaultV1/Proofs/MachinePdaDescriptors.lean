import VaultV1.Proofs.MachineProgramKeyGeometry

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaDescriptors
open ArtifactMachine MachineFrameGeometry MachineCpiVisibility

def DescriptorVisible (S : UInt64 → Prop) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => WordVisible S p ∧ WordVisible S (p + 8) ∧
      DescriptorVisible S (p + 16) n

def RefBytesVisible (S : UInt64 → Prop) (s : SvmState) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => BytesVisible S (s.readU64 p) (s.readU64 (p + 8)).toNat ∧
      RefBytesVisible S s (p + 16) n

theorem slices_of_parts (S : UInt64 → Prop) (s : SvmState) (p : UInt64) (n : Nat)
    (descriptors : DescriptorVisible S p n) (bytes : RefBytesVisible S s p n) :
    SlicesVisible S s p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    exact ⟨descriptors.1, descriptors.2.1, bytes.1,
      ih (p + 16) descriptors.2.2 bytes.2⟩

theorem workspace_descriptors (sp : UInt64) (room : 568 ≤ sp.toNat)
    (off n : Nat) (fits : off + 16 * n ≤ 448) :
    DescriptorVisible (privateRegion sp) (sp - 448 + UInt64.ofNat off) n := by
  induction n generalizing off with
  | zero => trivial
  | succ n ih =>
    have first := word_of_offsets (privateRegion sp)
      (sp - 448 + UInt64.ofNat off)
      (workspace_offsets sp room off 8 (by omega))
    have second := word_of_offsets (privateRegion sp)
      (sp - 448 + UInt64.ofNat (off + 8))
      (workspace_offsets sp room (off + 8) 8 (by omega))
    have tail := ih (off + 16) (by omega)
    refine ⟨first, ?_, ?_⟩
    · simpa only [UInt64.add_assoc, UInt64.ofNat_add, UInt64.reduceOfNat] using second
    · simpa only [UInt64.add_assoc, UInt64.ofNat_add, UInt64.reduceOfNat] using tail

private theorem offset_address (sp : UInt64) (off rem : Nat)
    (constant : -(448 : UInt64) + UInt64.ofNat off = -UInt64.ofNat rem) :
    sp - 448 + UInt64.ofNat off = sp - UInt64.ofNat rem := by
  simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc] using
    congrArg (fun t : UInt64 => sp + t) constant

/-- Every descriptor word of every reached PDA call lies in the actual 448-byte
source workspace. No descriptor contents or seed-byte values are assumed. -/
theorem reached_descriptors {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat) :
    DescriptorVisible (privateRegion x.initStackSp) (evalCallArgs ir args).1
      (evalCallArgs ir args).2.1.toNat := by
  have policy (n : Nat) (count : n ≤ 4) :
      DescriptorVisible (privateRegion x.initStackSp) (x.initStackSp - 368) n := by
    have v := workspace_descriptors x.initStackSp room 80 n (by omega)
    have addr := offset_address x.initStackSp 80 368 (by decide)
    rw [addr] at v
    simpa only [UInt64.reduceOfNat] using v
  have vault : DescriptorVisible (privateRegion x.initStackSp) (x.initStackSp - 256) 2 := by
    have v := workspace_descriptors x.initStackSp room 192 2 (by decide)
    have addr := offset_address x.initStackSp 192 256 (by decide)
    rw [addr] at v
    simpa only [UInt64.reduceOfNat] using v
  rcases MachinePdaCpiArgs.reached_pda_args reach with h | h | h
  · rw [h]
    exact policy 3 (by decide)
  · rw [h]
    exact policy 4 (by decide)
  · rw [h]
    exact vault

/-- The reached PDA host frame now depends only on the referenced seed-byte
footprint. Descriptor words, program key, output and bump geometry are proved. -/
theorem reached_frame_of_ref_bytes {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (p n pid out bp : UInt64) (argsEq : evalCallArgs ir args = (p,n,pid,out,bp))
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem)
    (references : RefBytesVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) p n.toNat) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address" (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  have descriptors := reached_descriptors reach room
  rw [argsEq] at descriptors
  have slices := slices_of_parts (privateRegion x.initStackSp)
    (SvmState.ofMemMeta ir.mem env) p n.toNat descriptors references
  exact MachineProgramKeyGeometry.reached_pda_frame_of_slices layout reach room stackLow
    p n pid out bp argsEq machMem rv post env' agree slices

end VaultV1.Proofs.MachinePdaDescriptors
