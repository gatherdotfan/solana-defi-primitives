import LeanSVM.Compiler.LowerStackAlloc

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerSyscallFraming LeanSVM.Compiler.LowerStackAlloc.Cursor

namespace VaultV1.Proofs.CompilerRent

/-- Exact Rent write from the pinned runtime, including all zero padding. -/
def rentWrite (p : UInt64) (s : SvmState) : SvmState :=
  s.writeBytes p s.rent.toBytes

theorem rent_meta (p : UInt64) (s : SvmState) :
    (rentWrite p s).toMeta = s.toMeta := writeBytes_meta _ _ _

theorem writeBytes_memory_rebase (p sp : UInt64) (s : SvmState) (bytes : List UInt8) :
    ({ s with stackSp := sp }.writeBytes p bytes).mem = (s.writeBytes p bytes).mem := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b bs ih => exact ih (p + 1) (s.writeU8 p b)

theorem rent_memory_rebase (p sp : UInt64) (s : SvmState) :
    (rentWrite p { s with stackSp := sp }).mem = (rentWrite p s).mem :=
  writeBytes_memory_rebase p sp s s.rent.toBytes

/-- All branches of the real compiler syscall semantics, including null and
invalid buffer rejection. No successful-execution assumption is needed. -/
theorem rent_call (args : Args) (mem : Memory) (host : SvmMeta) :
    solanaSyscallSem.call "sol_get_rent_sysvar" args mem host =
      if args.1 == 0 then some (1, mem, host)
      else if args.1.toNat ≥ ACC_MEM_LO.toNat || args.1.toNat % 8 != 0 then none
      else some (0, (rentWrite args.1 (SvmState.ofMemMeta mem host)).mem, host) := by
  unfold solanaSyscallSem sysGetRent
  by_cases hz : (args.1 == 0) = true
  · simp only [hz, ite_true]
    rfl
  · simp only [hz, Bool.false_eq_true, ite_false]
    by_cases hg : (decide (args.1.toNat ≥ ACC_MEM_LO.toNat) || args.1.toNat % 8 != 0) = true
    · simp only [hg, ite_true]
    · simp only [hg, Bool.false_eq_true, ite_false]
      change some (0, (rentWrite args.1 (SvmState.ofMemMeta mem host)).mem,
        (rentWrite args.1 (SvmState.ofMemMeta mem host)).toMeta) = _
      rw [rent_meta, SvmState.toMeta_ofMemMeta]

/-- Rent is independent of the allocation cursor. This supplies the missing
semantic premise for an extended cursor lift; it does not modify SDK checking. -/
theorem rent_syscall_rebase (args : Args) (mem : Memory) (host : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call "sol_get_rent_sysvar" args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call "sol_get_rent_sysvar" args mem host) := by
  rw [rent_call, rent_call]
  split
  · rfl
  · split
    · rfl
    · change some (0, (rentWrite args.1
          { SvmState.ofMemMeta mem host with stackSp := sp }).mem, _) = _
      rw [rent_memory_rebase]
      rfl

/-- Identical rent metadata produces identical bytes, so dirty compiler-private
memory cannot influence the visible result of this syscall. -/
theorem rent_write_agree (R : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (hm : MemAgreeOutside R s.mem t.mem) (hr : s.rent = t.rent) :
    MemAgreeOutside R (rentWrite p s).mem (rentWrite p t).mem := by
  unfold rentWrite
  rw [hr]
  exact writeBytes_agree R s t p t.rent.toBytes hm

/-- Full syscall framing for every successful compiler-level call, including
the null-pointer return. The second execution is constructed from memory
agreement; its return value and complete host metadata are exactly equal. -/
theorem rent_calls_agree (R : UInt64 → Prop) (args : Args)
    (m₁ m₂ : Memory) (h : SvmMeta) (rv : UInt64) (m₁' : Memory) (h' : SvmMeta)
    (hm : MemAgreeOutside R m₁ m₂)
    (run : solanaSyscallSem.call "sol_get_rent_sysvar" args m₁ h = some (rv, m₁', h')) :
    ∃ m₂', solanaSyscallSem.call "sol_get_rent_sysvar" args m₂ h = some (rv, m₂', h') ∧
      MemAgreeOutside R m₁' m₂' := by
  rw [rent_call] at run ⊢
  split at run
  next hz =>
    cases run
    exact ⟨m₂, by simp only [hz, ite_true], hm⟩
  next hz =>
    split at run
    next => contradiction
    next hg =>
      cases run
      refine ⟨(rentWrite args.1 (SvmState.ofMemMeta m₂ h)).mem, ?_, ?_⟩
      · simp only [hz, hg, Bool.false_eq_true, ite_false]
      · exact rent_write_agree R _ _ args.1 hm rfl

/-- Arbitrary reserved spill/ABI bytes are preserved whenever the 24-byte rent
output is separated from them. Geometry is an explicit site obligation. -/
theorem rent_protected (s : SvmState) (p : UInt64) (reserved : UInt64 → Prop)
    (hn : p.toNat + 24 ≤ 2 ^ 64) (hs : BufferSeparated p 24 reserved)
    (a : UInt64) (ha : reserved a) : (rentWrite p s).mem a = s.mem a := by
  apply SvmState.writeBytes_mem_outside
  · simpa only [RentSysvar.toBytes_length] using hn
  · have hb : ¬ Buffer p 24 a := fun h => hs a h ha
    unfold Buffer at hb
    rw [RentSysvar.toBytes_length]
    omega

end VaultV1.Proofs.CompilerRent
