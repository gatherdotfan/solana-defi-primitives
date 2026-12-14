import VaultV1.Proofs.CompilerCpiWindows
import VaultV1.Proofs.CompilerSystemCpi
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.CompilerCpiRuntime

/-! Native top-level CPI host semantics. Baseline snapshots are absent and no
linked callee is installed, as in the actual top-level serializer. This restriction
is necessary: a nested baseline may embed all memory in exact host metadata. -/

private def observe : SvmStep UInt64 → Option (UInt64 × Memory × SvmMeta)
  | .ok code state => some (code, state.mem, state.toMeta)
  | .err _ _ => none

private theorem observe_ite (condition : Prop) [Decidable condition] (left right : SvmStep UInt64) :
    observe (if condition then left else right) = if condition then observe left else observe right := by
  split <;> rfl

private theorem observe_ok (code : UInt64) (state : SvmState) :
    observe (.ok code state) = some (code, state.mem, state.toMeta) := rfl

private theorem observe_error (code : UInt64) (state : SvmState) : observe (.err code state) = none := rfl

/-- The actual native syscall, retaining all pointer, privilege, callee, length
and transaction-budget rejection branches. This is a symbolic unfolding theorem. -/
theorem call_exact (mem : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = []) :
    solanaSyscallSem.call "sol_invoke_signed_c" args mem host =
      let inv := invocation mem host args
      if args.1 == 0 || (args.2.2.1 != 0 && args.2.1 == 0) || args.2.2.1 > 255 then none
      else if !cpiPrivilegesValid mem inv || !cpiAccountInfosValid inv then none
      else let result := defaultCpiHandler mem inv
        if result.1 != 0 then none
        else if !cpiDataLensValid mem result.2 inv inv.infos then none
        else let growth := cpiTotalDataIncrease mem result.2 inv inv.infos
          if host.txDataAllocated + growth < host.txDataAllocated ||
            host.txDataAllocated + growth > MAX_TX_DATA_ALLOC then none
          else some (0, cpiMemory mem result.2 host inv, cpiHost mem result.2 host inv) := by
  change observe (sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
    (SvmState.ofMemMeta mem host)) = _
  unfold sysInvokeSignedC invocation cpiMemory cpiHost cpiWindows cpiReturn
  simp only [SvmState.ofMemMeta, native, baseline, linked, cpiModeOf, List.contains_nil,
    Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false,
    show (CpiWritebackMode.direct == CpiWritebackMode.committed) = false from rfl,
    observe_ite, observe_ok, observe_error, SvmState.toMeta]
  rfl

/-- Complete host-call outcomes: failure agrees, or return code and ALL host
metadata agree while memory agrees outside the compiler-private region. -/
def CallsRelated (S : UInt64 → Prop)
    (left right : Option (UInt64 × Memory × SvmMeta)) : Prop :=
  match left, right with
  | none, none => True
  | some (rc, mem, host), some (rc', mem', host') =>
    rc = rc' ∧ host = host' ∧ MemAgreeOutside S mem mem'
  | _, _ => False

/-- Runtime filtering composition. Native Allocate/Assign discharge the proposal
relation in `CompilerSystemCpi`; no successful runtime result is assumed here. -/
theorem calls_related (S : UInt64 → Prop) (mem other : Memory) (host : SvmMeta) (args : Args)
    (native : host.cpiHandler = defaultCpiHandler)
    (baseline : host.cpiBaselineMem = none) (linked : host.linkedCalleeProgs = [])
    (returns : host.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside S mem other)
    (instruction : CompilerCpiDecoding.InstructionVisible S args.1)
    (infos : CompilerCpiDecoding.InfosVisible S args.2.1 args.2.2.1.toNat)
    (privileges : CompilerCpiPrivileges.Visible S (SvmState.ofMemMeta mem host) (invocation mem host args))
    (visible : CompilerCpiWindows.Visible S (invocation mem host args))
    (proposal : (defaultCpiHandler mem (invocation mem host args)).1 =
        (defaultCpiHandler other (invocation mem host args)).1 ∧
      MemAgreeOutside S (defaultCpiHandler mem (invocation mem host args)).2
        (defaultCpiHandler other (invocation mem host args)).2) :
    CallsRelated S (solanaSyscallSem.call "sol_invoke_signed_c" args mem host)
      (solanaSyscallSem.call "sol_invoke_signed_c" args other host) := by
  let inv := invocation mem host args
  let s := SvmState.ofMemMeta mem host
  let t := SvmState.ofMemMeta other host
  let p := SvmState.ofMemMeta (defaultCpiHandler mem inv).2 host
  let q := SvmState.ofMemMeta (defaultCpiHandler other inv).2 host
  have sameInv : invocation mem host args = invocation other host args :=
    CompilerCpiDecoding.invocation_agree S s t args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      host.callerProgramId host.txDataAllocated host.callerSlotPrivileges agree instruction infos
  have priv := CompilerCpiPrivileges.privileges_agree S s t inv agree privileges
  have lengths := CompilerCpiWindows.lengths_agree S s t p q inv inv.infos
    (fun _ h => h) agree proposal.2 privileges visible
  have growth := CompilerCpiWindows.growth_agree S s t p q inv inv.infos
    (fun _ h => h) agree proposal.2 privileges visible
  have memory : MemAgreeOutside S (cpiMemory mem p.mem host inv) (cpiMemory other q.mem host inv) := by
    have result := CompilerCpiWindows.filtered_agree S s t p q inv .direct agree proposal.2 privileges visible
    unfold cpiMemory cpiWindows
    simp only [cpiModeOf, SvmState.ofMemMeta, linked, List.contains_nil, Bool.false_eq_true, ite_false]
    exact result
  change cpiTotalDataIncrease mem p.mem inv inv.infos = cpiTotalDataIncrease other q.mem inv inv.infos at growth
  have metadata : cpiHost mem p.mem host inv = cpiHost other q.mem host inv := by
    unfold cpiHost cpiReturn
    simp only [returns]
    rw [growth]
  rw [call_exact mem host args native baseline linked, call_exact other host args native baseline linked]
  rw [← sameInv]
  change CallsRelated S
    (if _ then none else if _ then none else if _ then none else if _ then none else if _ then none
      else some (0, cpiMemory mem p.mem host inv, cpiHost mem p.mem host inv))
    (if _ then none else if _ then none else if _ then none else if _ then none else if _ then none
      else some (0, cpiMemory other q.mem host inv, cpiHost other q.mem host inv))
  change cpiPrivilegesValid mem inv = cpiPrivilegesValid other inv at priv
  change cpiDataLensValid mem p.mem inv inv.infos = cpiDataLensValid other q.mem inv inv.infos at lengths
  change cpiTotalDataIncrease mem p.mem inv inv.infos = cpiTotalDataIncrease other q.mem inv inv.infos at growth
  dsimp only [s, t, p, q, inv, SvmState.ofMemMeta] at priv lengths growth metadata memory
  rw [← priv, ← proposal.1, ← lengths, ← growth]
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · split
          · trivial
          · exact ⟨rfl, metadata, memory⟩

end VaultV1.Proofs.CompilerCpiRuntime
