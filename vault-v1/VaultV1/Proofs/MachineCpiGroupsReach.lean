import VaultV1.Proofs.MachineCpiSignerGroupPointer
import VaultV1.Proofs.MachineCpiSeeds

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiGroupsReach
open ArtifactMachine MachineFrameGeometry MachineCpiVisibility

theorem reached_of_slices {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (slices : LeanSVM.Compiler.LowerSyscallFraming.SlicesVisible
      (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem env)
      (x.initStackSp - 256) 3) :
    CompilerCpiDecoding.GroupsVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 16) 1 := by
  let s := SvmState.ofMemMeta ir.mem env
  have pointer := MachineCpiSignerGroupPointer.reached_any room reach
  have count := MachineCpiSignerGroupCount.reached_any room reach
  have pEq : s.readU64 (x.initStackSp - 16) = x.initStackSp - 256 := by
    simpa [s] using (svmState_readU64_eq_loadBytes s (x.initStackSp - 16)).trans pointer
  have plus : x.initStackSp - 16 + 8 = x.initStackSp - 8 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have nEq : s.readU64 (x.initStackSp - 16 + 8) = 3 := by
    rw [plus]
    simpa [s] using (svmState_readU64_eq_loadBytes s (x.initStackSp - 8)).trans count
  have address16 : x.initStackSp - 16 = x.initStackSp - 448 + UInt64.ofNat 432 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have address8 : x.initStackSp - 8 = x.initStackSp - 448 + UInt64.ofNat 440 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  change LeanSVM.Compiler.LowerSyscallFraming.WordVisible (privateRegion x.initStackSp) (x.initStackSp - 16) ∧
    LeanSVM.Compiler.LowerSyscallFraming.WordVisible (privateRegion x.initStackSp) (x.initStackSp - 16 + 8) ∧
    LeanSVM.Compiler.LowerSyscallFraming.SlicesVisible (privateRegion x.initStackSp)
      s (s.readU64 (x.initStackSp - 16)) (s.readU64 (x.initStackSp - 16 + 8)).toNat ∧ True
  refine ⟨?_, ?_, ?_, trivial⟩
  · rw [address16]
    exact word_of_offsets _ _ (workspace_offsets x.initStackSp room 432 8 (by decide))
  · rw [plus, address8]
    exact word_of_offsets _ _ (workspace_offsets x.initStackSp room 440 8 (by decide))
  · rw [pEq, nEq]
    simpa using slices

/-- The remaining live signer-group proof is reduced to the six descriptor
words produced by vault initialization; the header and visibility geometry
are no longer assumptions. -/
theorem reached_of_descriptor_words {x : LowerObservation.Input}
    {f fc depth saved ir env dst args rest} (recipient : Ptr)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (recipientAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr recipient).toNat)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env)
    (descriptors : let s := SvmState.ofMemMeta ir.mem env
      let buf := x.initStackSp - 264
      s.readU64 (buf + 8) = buf ∧ s.readU64 (buf + 16) = 8 ∧
      s.readU64 (buf + 24) = AccountView.keyPtr recipient ∧
      s.readU64 (buf + 32) = 32 ∧ s.readU64 (buf + 40) = buf + 88 ∧
      s.readU64 (buf + 48) = 1) :
    CompilerCpiDecoding.GroupsVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 16) 1 := by
  let buf := x.initStackSp - 264
  let s := SvmState.ofMemMeta ir.mem env
  have address : buf = x.initStackSp - 448 + 184 := by
    simp only [buf, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have seedAddress : buf + 8 = x.initStackSp - 256 := by
    simp only [buf, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have slices := MachineCpiSeeds.from_descriptors x.initStackSp buf recipient s
    room stackLow address recipientAbove recipientBound descriptors
  rw [seedAddress] at slices
  exact reached_of_slices room reach slices
end VaultV1.Proofs.MachineCpiGroupsReach
