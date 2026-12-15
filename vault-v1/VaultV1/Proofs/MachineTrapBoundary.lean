import VaultV1.Proofs.ArtifactMachine
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine
namespace VaultV1.Proofs.MachineTrapBoundary

def MachineTraps (code : Array LeanSVM.SBPF.Insn) (rodata : ByteArray) (x : LeanSVM.Compiler.LowerObservation.Input) : Prop :=
  ∃ initial final, MachineInputRel rodata x initial ∧
    (∃ fuel, machineRun code rodata fuel initial = final) ∧ final.status = .trapped

theorem trap_excludes_halt (code : Array LeanSVM.SBPF.Insn) (rodata : ByteArray)
    (x : LeanSVM.Compiler.LowerObservation.Input) (out : LeanSVM.Compiler.LowerObservation.Output) (trap : MachineTraps code rodata x) :
    ¬ MachineHalts code rodata x out := by
  intro halt
  obtain ⟨s0, st, ⟨h0,_⟩, ⟨ft, ht⟩, statusT⟩ := trap
  obtain ⟨s1, sh, ⟨h1,_⟩, ⟨fh, hh⟩, statusH, _⟩ := halt
  have sameStart : s0 = s1 := h0.trans h1.symm
  rw [← sameStart] at hh
  have stableT : (machineRun code rodata ft s0).status ≠ .running := by
    rw [ht, statusT]
    decide
  have stableH : (machineRun code rodata fh s0).status ≠ .running := by
    rw [hh, statusH]
    decide
  have equalFinal : st = sh := by
    rcases Nat.le_total ft fh with le | le
    · have h := machineRun_status_stable code rodata s0 ft (fh-ft) stableT
      rw [Nat.add_sub_of_le le] at h
      exact ht.symm.trans (h.symm.trans hh)
    · have h := machineRun_status_stable code rodata s0 fh (ft-fh) stableH
      rw [Nat.add_sub_of_le le] at h
      exact ht.symm.trans (h.trans hh)
  rw [equalFinal, statusH] at statusT
  cases statusT

/-- A failing host syscall becomes a machine trap at the call instruction,
without manufacturing a normal return or applying a host write. -/
theorem failed_syscall_traps (code : Array LeanSVM.SBPF.Insn)
    (s : MachineState) (sym : String)
    (failed : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call sym
      (s.regs LeanSVM.SBPF.Reg.r1, s.regs LeanSVM.SBPF.Reg.r2,
       s.regs LeanSVM.SBPF.Reg.r3, s.regs LeanSVM.SBPF.Reg.r4,
       s.regs LeanSVM.SBPF.Reg.r5) s.mem s.host = none) :
    (stepAt code s (.callSyscall sym)).status = .trapped ∧
    (stepAt code s (.callSyscall sym)).mem = s.mem ∧
    (stepAt code s (.callSyscall sym)).host = s.host := by
  simp [stepAt, callSyscall, failed]

end VaultV1.Proofs.MachineTrapBoundary
