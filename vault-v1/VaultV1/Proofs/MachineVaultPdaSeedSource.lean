import VaultV1.Proofs.MachinePdaDescriptors
import VaultV1.Proofs.CreateDerivation

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineVaultPdaSeedSource
open MachineFrameGeometry MachineCpiVisibility MachinePdaDescriptors Create

theorem refs_mem_ext (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (n : Nat) (same : s.mem = t.mem)
    (refs : RefBytesVisible S s p n) : RefBytesVisible S t p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    change BytesVisible S (t.readU64 p) (t.readU64 (p + 8)).toNat ∧
      RefBytesVisible S t (p + 16) n
    have read (q : UInt64) : t.readU64 q = s.readU64 q := by
      simp only [svmState_readU64_eq_loadBytes, same]
    exact ⟨by simpa only [read] using refs.1, ih (p + 16) refs.2⟩

/-- The actual source Vault-PDA seed state references only the namespace in
caller workspace and the authenticated recipient account key. -/
theorem source_references (sp buf : Ptr) (recipient : AccountView) (s : SvmState)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64) :
    RefBytesVisible (privateRegion sp) (seedState buf s recipient) (buf + 8) 2 := by
  have bufBound : buf.toNat + 40 < 2 ^ 64 := by
    rw [address]
    have w := workspace_buffer sp room 184 40 (by decide)
    have upper : sp.toNat < 2 ^ 64 := sp.toNat_lt
    simp only [UInt64.reduceOfNat] at w
    omega
  obtain ⟨p0, n0, p1, n1⟩ := seed_descriptors buf s recipient bufBound
  simp only [RefBytesVisible, UInt64.add_assoc, UInt64.reduceAdd, p0, n0, p1, n1,
    UInt64.reduceToNat]
  constructor
  · apply bytes_of_offsets
    intro off inside
    have v := workspace_offsets sp room 184 8 (by decide) off inside
    simpa only [UInt64.reduceOfNat, ← address] using v
  · constructor
    · exact bytes_of_offsets _ _ _
        (account_offsets sp (AccountView.keyPtr recipient) 32 room stackLow recipientAbove recipientBound)
    · trivial

/-- Source seed geometry transfers to the live IR host input when the pending
source/IR memory correspondence is supplied at the Vault PDA call. -/
theorem reached_references_of_source_mem (sp buf : Ptr) (recipient : AccountView)
    (s : SvmState) (ir : IRState) (env : SvmMeta)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (same : ir.mem = (seedState buf s recipient).mem) :
    RefBytesVisible (privateRegion sp) (SvmState.ofMemMeta ir.mem env) (buf + 8) 2 := by
  apply refs_mem_ext _ (seedState buf s recipient) _ _ _
  · simpa only [SvmState.ofMemMeta] using same.symm
  · exact source_references sp buf recipient s room stackLow address
      recipientAbove recipientBound

/-- At the actual Vault PDA site, source seed memory equality discharges the
last seed-byte premise of the spill-frame rule. The equality is the remaining
source-to-IR state correspondence obligation. -/
theorem reached_frame_of_source_mem {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (buf : Ptr) (recipient : AccountView) (s : SvmState)
    (address : buf = x.initStackSp - 448 + 184)
    (recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (argsEq : evalCallArgs ir args =
      (buf + 8, 2, afterAccsPtr x.ptr specs + 8 + ixLen,
        x.initStackSp - 208, x.initStackSp - 176))
    (same : ir.mem = (seedState buf s recipient).mem)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside
      (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame
      (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs ir args) m env) ir.mem machMem rv post env' := by
  have refs := reached_references_of_source_mem x.initStackSp buf recipient s ir env
    room stackLow address recipientAbove recipientBound same
  exact MachinePdaDescriptors.reached_frame_of_ref_bytes layout reach room stackLow
    (buf + 8) 2 (afterAccsPtr x.ptr specs + 8 + ixLen)
    (x.initStackSp - 208) (x.initStackSp - 176)
    argsEq machMem rv post env' agree refs

end VaultV1.Proofs.MachineVaultPdaSeedSource
