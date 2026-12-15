import VaultV1.Proofs.CompilerNativeCpi
import VaultV1.Proofs.CompilerCpiRuntime
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.CompilerCpiSpillFrame

/-! Native System CPI relational spill framing for the actual runtime. Unlike an
arbitrary-host privacy premise, all native callee, authorization, length/budget,
write-window and host-observation facts are proved from concrete read footprints.
These local contracts still require the reached artifact sites to supply those
footprints and the authentic top-level host configuration. -/

private theorem call_protected (F : UInt64 → Prop) (mem : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = [])
    (frame : ∀ a, F a → (defaultCpiHandler mem (invocation mem host args)).2 a = mem a)
    (rc : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" args mem host = some (rc, post, host')) :
    ∀ a, F a → post a = mem a := by
  rw [CompilerCpiRuntime.call_exact mem host args native baseline linked] at run
  dsimp only at run
  split at run
  · cases run
  · split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · cases run
            intro a protectedByte
            unfold cpiMemory
            split
            · exact frame a protectedByte
            · rfl

/-- A reached native System CPI preserves any proven output-disjoint region,
including caller-owned seed descriptors. No successful native operation is
assumed: the statement covers every returning result code. -/
theorem native_protected (S F : UInt64 → Prop) (mem : Memory)
    (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none)
    (linked : host.linkedCalleeProgs = [])
    (inputs : CompilerNativeCpi.Inputs S F (SvmState.ofMemMeta mem host)
      (invocation mem host args))
    (rc : UInt64) (post : Memory) (host' : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" args mem host =
      some (rc, post, host')) :
    ∀ a, F a → post a = mem a := by
  have frame := CompilerNativeCpi.other_protected S F
    (SvmState.ofMemMeta mem host) (SvmState.ofMemMeta mem host)
    (invocation mem host args) (by intro a _; rfl) inputs
  exact call_protected F mem host args native baseline linked frame
    rc post host' run

private theorem related_success (S : UInt64 → Prop) (left right : Option (UInt64 × Memory × SvmMeta))
    (related : CompilerCpiRuntime.CallsRelated S left right)
    (rc : UInt64) (post : Memory) (host' : SvmMeta) (run : left = some (rc, post, host')) :
    ∃ other, right = some (rc, other, host') ∧ MemAgreeOutside S post other := by
  cases outcome : right with
  | none => simp only [run, outcome, CompilerCpiRuntime.CallsRelated] at related
  | some result =>
    rcases result with ⟨code, mem, host⟩
    rw [run, outcome] at related
    obtain ⟨rfl, rfl, agree⟩ := related
    exact ⟨mem, rfl, agree⟩

/-- The complete actual native CPI call relation. No successful call, decoded
privilege conclusion or desired post-state is supplied as a premise. -/
theorem calls_related (S F : UInt64 → Prop) (mem other : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = [])
    (returns : host.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside S mem other)
    (instruction : CompilerCpiDecoding.InstructionVisible S args.1)
    (infos : CompilerCpiDecoding.InfosVisible S args.2.1 args.2.2.1.toNat)
    (privileges : CompilerCpiPrivileges.Visible S (SvmState.ofMemMeta mem host) (invocation mem host args))
    (windows : CompilerCpiWindows.Visible S (invocation mem host args))
    (inputs : CompilerNativeCpi.Inputs S F (SvmState.ofMemMeta mem host) (invocation mem host args)) :
    CompilerCpiRuntime.CallsRelated S (solanaSyscallSem.call "sol_invoke_signed_c" args mem host)
      (solanaSyscallSem.call "sol_invoke_signed_c" args other host) := by
  exact CompilerCpiRuntime.calls_related S mem other host args native baseline linked returns
    agree instruction infos privileges windows
    (CompilerNativeCpi.proposals_agree S F (SvmState.ofMemMeta mem host) (SvmState.ofMemMeta other host)
      (invocation mem host args) agree privileges inputs)

/-- The SDK machine spill contract for actual native Allocate or Assign. -/
theorem spill_frame (S F : UInt64 → Prop) (mem other : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = [])
    (returns : host.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside S mem other)
    (instruction : CompilerCpiDecoding.InstructionVisible S args.1)
    (infos : CompilerCpiDecoding.InfosVisible S args.2.1 args.2.2.1.toNat)
    (privileges : CompilerCpiPrivileges.Visible S (SvmState.ofMemMeta mem host) (invocation mem host args))
    (windows : CompilerCpiWindows.Visible S (invocation mem host args))
    (inputs : CompilerNativeCpi.Inputs S F (SvmState.ofMemMeta mem host) (invocation mem host args)) (rc : UInt64) (post : Memory) (host' : SvmMeta) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_invoke_signed_c" args m host)
      mem other rc post host' := by
  have related := calls_related S F mem other host args native baseline linked returns
    agree instruction infos privileges windows inputs
  have sameInv : invocation mem host args = invocation other host args :=
    CompilerCpiDecoding.invocation_agree S (SvmState.ofMemMeta mem host) (SvmState.ofMemMeta other host)
      args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      host.callerProgramId host.txDataAllocated host.callerSlotPrivileges agree instruction infos
  have protectedOutput : ∀ a, F a → (defaultCpiHandler other (invocation other host args)).2 a = other a := by
    rw [← sameInv]
    exact CompilerNativeCpi.other_protected S F (SvmState.ofMemMeta mem host) (SvmState.ofMemMeta other host)
      (invocation mem host args) agree inputs
  constructor
  · intro run
    obtain ⟨next, actual, _⟩ := related_success S _ _ related rc post host' run
    exact ⟨next, actual⟩
  · intro run post₂ run₂
    dsimp only at run run₂
    have result := related
    rw [run, run₂] at result
    exact ⟨result.2.2, call_protected F other host args native baseline linked protectedOutput rc post₂ host' run₂⟩

/-- Invalid calls also agree: no success-only interpretation is needed. -/
theorem failure_agreement (S F : UInt64 → Prop) (mem other : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = [])
    (returns : host.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside S mem other)
    (instruction : CompilerCpiDecoding.InstructionVisible S args.1)
    (infos : CompilerCpiDecoding.InfosVisible S args.2.1 args.2.2.1.toNat)
    (privileges : CompilerCpiPrivileges.Visible S (SvmState.ofMemMeta mem host) (invocation mem host args))
    (windows : CompilerCpiWindows.Visible S (invocation mem host args))
    (inputs : CompilerNativeCpi.Inputs S F (SvmState.ofMemMeta mem host) (invocation mem host args)) :
    solanaSyscallSem.call "sol_invoke_signed_c" args mem host = none ↔
      solanaSyscallSem.call "sol_invoke_signed_c" args other host = none := by
  have related := calls_related S F mem other host args native baseline linked returns
    agree instruction infos privileges windows inputs
  cases first : solanaSyscallSem.call "sol_invoke_signed_c" args mem host <;>
    cases second : solanaSyscallSem.call "sol_invoke_signed_c" args other host <;>
    simp_all only [CompilerCpiRuntime.CallsRelated, reduceCtorEq]

end VaultV1.Proofs.CompilerCpiSpillFrame
