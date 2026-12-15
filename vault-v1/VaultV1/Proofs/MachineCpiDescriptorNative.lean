import VaultV1.Proofs.MachineCpiInputs
import VaultV1.Proofs.CompilerCpiSpillFrame
import VaultV1.Proofs.MachineWriteInfoExecution
import VaultV1.Proofs.MachineCpiSite

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
namespace VaultV1.Proofs.MachineCpiDescriptorNative
set_option maxRecDepth 1024
open Create MachineCpiInputs MachineFrameGeometry

def descriptorRegion (sp : UInt64) : UInt64 → Prop := Buffer (sp - 256) 48

private theorem descriptor_bound (sp : UInt64) (room : 568 ≤ sp.toNat) :
    (sp - 256).toNat = sp.toNat - 256 := by
  have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
  simpa using h

private theorem scratch_info_separate (sp buffer vault system : UInt64)
    (g : Geometry sp buffer vault system) :
    BufferSeparated (buffer + 56 + 16) 8 (descriptorRegion sp) := by
  intro a inside covered
  have base := descriptor_bound sp g.room
  have bufferNat : buffer.toNat = sp.toNat - 168 := by
    rw [g.bufferAddress]
    have h := MachineWriteInfoExecution.stack_byte_nat sp g.room 448 280
      (by decide) (by decide)
    change (sp - 448 + 280).toNat = sp.toNat - 448 + 280 at h
    rw [h]
    have room := g.room
    omega
  have infoNat : (buffer + 56 + 16).toNat = buffer.toNat + 72 := by
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact u64_add_toNat_noWrap (by change buffer.toNat + 72 < 2 ^ 64; have bound := g.bufferBound; omega)
  change (buffer + 56 + 16).toNat ≤ a.toNat ∧
    a.toNat < (buffer + 56 + 16).toNat + 8 at inside
  change (sp - 256).toNat ≤ a.toNat ∧
    a.toNat < (sp - 256).toNat + 48 at covered
  rw [infoNat, bufferNat] at inside
  rw [base] at covered
  omega

private theorem account_separate (sp p : UInt64) (room : 568 ≤ sp.toNat)
    (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (account : ACC_MEM_LO.toNat ≤ p.toNat) (n : Nat) :
    BufferSeparated p n (descriptorRegion sp) := by
  intro a inside covered
  have base := descriptor_bound sp room
  change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at inside
  change (sp - 256).toNat ≤ a.toNat ∧
    a.toNat < (sp - 256).toNat + 48 at covered
  rw [base] at covered
  omega

/-- The actual Allocate image has native input geometry that protects every
seed descriptor byte, in addition to the compiler's private spill interval. -/
theorem allocation_inputs (sp buffer vault system seeds : UInt64)
    (s : SvmState) (g : Geometry sp buffer vault system)
    (pin : SystemKey s system) :
    CompilerNativeCpi.Inputs (privateRegion sp) (descriptorRegion sp)
      (allocationState s system vault seeds buffer)
      (invocation (allocationState s system vault seeds buffer) buffer) := by
  have original := MachineCpiInputs.allocation_inputs sp buffer vault system seeds s g pin
  obtain ⟨_, _, wireOpcode, _, info, wireInfos, ip, lp, dp⟩ :=
    Create.allocation_wire s system vault seeds buffer g.bufferBound
  cases original with
  | allocate acc rest infos sys length opcode program owner op space geometry =>
    have accEq : acc = info := by
      exact (List.cons.inj (infos.symm.trans wireInfos)).1
    subst acc
    refine .allocate info rest infos sys length opcode program owner op space ?_
    refine ⟨geometry.infoBound, geometry.lengthBound, geometry.dataBound, ?_, ?_, ?_⟩
    · rw [ip]
      exact scratch_info_separate sp buffer vault system g
    · rw [lp]
      have account : ACC_MEM_LO.toNat ≤ (vault + ABI.accLamportsOffset + 8).toNat := by
        simp only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd]
        rw [show (vault + (80 : UInt64)).toNat = vault.toNat + 80 from g.vaultOffset 80 (by decide)]
        have above := g.vaultAbove
        omega
      exact account_separate sp _ g.room g.stackLow account 8
    · rw [dp]
      have account : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr vault).toNat := by
        change ACC_MEM_LO.toNat ≤ (vault + 88).toNat
        rw [show (vault + (88 : UInt64)).toNat = vault.toNat + 88 from g.vaultOffset 88 (by decide)]
        have above := g.vaultAbove
        omega
      exact account_separate sp _ g.room g.stackLow account _
  | assign acc rest infos sys length opcode program owner op newOwner data copy bound separate =>
    rw [wireOpcode] at opcode
    cases opcode

theorem allocation_call_preserves (sp buffer vault system seeds : UInt64)
    (s u : SvmState) (g : Geometry sp buffer vault system)
    (pin : SystemKey s system)
    (image : u = allocationState s system vault seeds buffer)
    (native : u.cpiHandler = defaultCpiHandler)
    (baseline : u.cpiBaselineMem = none)
    (linked : u.linkedCalleeProgs = [])
    (rc : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c"
      (MachineCpiSite.args buffer) u.mem u.toMeta = some (rc, post, host')) :
    ∀ a, descriptorRegion sp a → post a = u.mem a := by
  have sourceInputs : CompilerNativeCpi.Inputs (privateRegion sp) (descriptorRegion sp)
      u (Create.invocation u buffer) := by
    rw [image]
    exact allocation_inputs sp buffer vault system seeds s g pin
  have runtimeInputs : CompilerNativeCpi.Inputs (privateRegion sp) (descriptorRegion sp)
      (SvmState.ofMemMeta u.mem u.toMeta)
      (LowerSyscallFraming.invocation u.mem u.toMeta (MachineCpiSite.args buffer)) := by
    simpa only [SvmState.ofMemMeta_toMeta, MachineCpiSite.invocation_eq] using sourceInputs
  exact CompilerCpiSpillFrame.native_protected (privateRegion sp) (descriptorRegion sp)
    u.mem u.toMeta (MachineCpiSite.args buffer) native baseline linked
    runtimeInputs rc post host' run

end VaultV1.Proofs.MachineCpiDescriptorNative
