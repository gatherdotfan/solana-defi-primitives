import VaultV1.Proofs.MachinePdaFinalSeedVisibility
import VaultV1.Proofs.MachinePdaHost

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open ProgramRefinement ProgramCallRefinement CompileProofs LowerProofs
open LeanSVM.Compiler.Proofs
namespace VaultV1.Proofs.MachinePdaDescriptorCarry
open MachineFrameGeometry ArtifactMachine

private theorem sub_nat (sp : UInt64) (room : 568 ≤ sp.toNat) (off : Nat)
    (fits : off ≤ 568) : (sp - UInt64.ofNat off).toNat = sp.toNat - off := by
  have small : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub_of_le sp (UInt64.ofNat off)
    (UInt64.le_iff_toNat_le.mpr (by rw [small]; omega)), small]

/-- The modeled PDA syscall can change its output digest and bump, but the
48-byte Squads seed-descriptor table lies before both output locations. The
statement covers successful return and exhausted-search return codes. -/
theorem squads_descriptors_preserved (sp p n pid : UInt64)
    (room : 568 ≤ sp.toNat) (mem : Memory) (host : SvmMeta)
    (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (p,n,pid,sp - 304,sp - 375) mem host = some (rv,post,host')) :
    ∀ a, Buffer (sp - 368) 48 a → post a = mem a := by
  have d : (sp - 368).toNat = sp.toNat - 368 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 368 (by decide)
  have o : (sp - 304).toNat = sp.toNat - 304 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 304 (by decide)
  have b : (sp - 375).toNat = sp.toNat - 375 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 375 (by decide)
  have output := MachinePdaHost.squads_output sp room
  have separate : BufferSeparated (sp - 304) 32 (Buffer (sp - 368) 48) := by
    intro a inside contained
    unfold Buffer at inside contained
    rw [d] at contained
    rw [o] at inside
    omega
  have bump : ¬ Buffer (sp - 368) 48 (sp - 375) := by
    unfold Buffer
    rw [d, b]
    omega
  exact CompilerSpillFrame.pda_call_protected (Buffer (sp - 368) 48)
    p n pid (sp - 304) (sp - 375) mem host rv post host'
    output.1 separate bump run

/-- Every one of the six eight-byte descriptor words survives the Squads PDA
syscall. The theorem is stated for any aligned word inside the 48-byte table. -/
theorem squads_descriptor_word_preserved (sp p n pid : UInt64)
    (room : 568 ≤ sp.toNat) (mem : Memory) (host : SvmMeta)
    (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (p,n,pid,sp - 304,sp - 375) mem host = some (rv,post,host'))
    (off : Nat) (fits : off + 8 ≤ 48) :
    LeanSVM.Compiler.Proofs.loadBytes post (sp - 368 + UInt64.ofNat off) .b8 =
      LeanSVM.Compiler.Proofs.loadBytes mem (sp - 368 + UInt64.ofNat off) .b8 := by
  have preserved := squads_descriptors_preserved sp p n pid room mem host rv post host' run
  have base : (sp - 368).toNat = sp.toNat - 368 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 368 (by decide)
  apply loadBytes_eq_of_mem_agree
  intro k hk
  change k < 8 at hk
  apply preserved
  change (sp - 368).toNat ≤
    (sp - 368 + UInt64.ofNat off + UInt64.ofNat k).toNat ∧
    (sp - 368 + UInt64.ofNat off + UInt64.ofNat k).toNat < (sp - 368).toNat + 48
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  rw [LeanSVM.Verify.u64_add_ofNat_toNat_noWrap (by
    rw [base]
    have large := sp.toNat_lt
    omega)]
  omega

/-- The Vault PDA syscall writes its digest and bump after the first four
eight-byte signer-seed descriptor words. It cannot change those descriptors
on either successful or exhausted-search return. -/
theorem vault_prefix_descriptors_preserved (sp p n pid : UInt64)
    (room : 568 ≤ sp.toNat) (mem : Memory) (host : SvmMeta)
    (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (p,n,pid,sp - 208,sp - 176) mem host = some (rv,post,host')) :
    ∀ a, Buffer (sp - 256) 32 a → post a = mem a := by
  have d : (sp - 256).toNat = sp.toNat - 256 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 256 (by decide)
  have o : (sp - 208).toNat = sp.toNat - 208 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 208 (by decide)
  have b : (sp - 176).toNat = sp.toNat - 176 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 176 (by decide)
  have output := MachinePdaHost.vault_output sp room
  have separate : BufferSeparated (sp - 208) 32 (Buffer (sp - 256) 32) := by
    intro a inside contained
    unfold Buffer at inside contained
    rw [d] at contained
    rw [o] at inside
    omega
  have bump : ¬ Buffer (sp - 256) 32 (sp - 176) := by
    unfold Buffer
    rw [d, b]
    omega
  exact CompilerSpillFrame.pda_call_protected (Buffer (sp - 256) 32)
    p n pid (sp - 208) (sp - 176) mem host rv post host'
    output.1 separate bump run

theorem vault_prefix_word_preserved (sp p n pid : UInt64)
    (room : 568 ≤ sp.toNat) (mem : Memory) (host : SvmMeta)
    (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (p,n,pid,sp - 208,sp - 176) mem host = some (rv,post,host'))
    (off : Nat) (fits : off + 8 ≤ 32) :
    loadBytes post (sp - 256 + UInt64.ofNat off) .b8 =
      loadBytes mem (sp - 256 + UInt64.ofNat off) .b8 := by
  have preserved := vault_prefix_descriptors_preserved sp p n pid
    room mem host rv post host' run
  have base : (sp - 256).toNat = sp.toNat - 256 := by
    simpa only [UInt64.reduceOfNat] using sub_nat sp room 256 (by decide)
  apply loadBytes_eq_of_mem_agree
  intro k hk
  change k < 8 at hk
  apply preserved
  change (sp - 256).toNat ≤
    (sp - 256 + UInt64.ofNat off + UInt64.ofNat k).toNat ∧
    (sp - 256 + UInt64.ofNat off + UInt64.ofNat k).toNat < (sp - 256).toNat + 32
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  rw [LeanSVM.Verify.u64_add_ofNat_toNat_noWrap (by
    rw [base]
    have large := sp.toNat_lt
    omega)]
  omega

end VaultV1.Proofs.MachinePdaDescriptorCarry
