import VaultV1.Proofs.CompilerSyscalls

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open VaultV1.Proofs.CompilerSyscalls

namespace VaultV1.Proofs.CompilerCpi

/-- The modeled CPI observes memory and explicit host fields, but never the
allocation cursor. This includes failed calls and arbitrary callee handlers.
It does not assert that a callee cannot read compiler-private memory. -/
theorem cpi_step_rebase (ix infos count seeds groups sp : UInt64) (s : SvmState) :
    sysInvokeSignedC ix infos count seeds groups { s with stackSp := sp } =
      CompilerSyscalls.rebaseStep sp (sysInvokeSignedC ix infos count seeds groups s) := by
  unfold sysInvokeSignedC
  dsimp only [cpiModeOf]
  repeat' first | rfl | split

/-- A prerequisite for an extended cursor lift, not a certificate for source
correspondence or for compiler-private scratch framing. -/
theorem cpi_syscall_rebase (args : Args) (mem : Memory) (host : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call "sol_invoke_signed_c" args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call "sol_invoke_signed_c" args mem host) := by
  change (match sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      { SvmState.ofMemMeta mem host with stackSp := sp } with
    | .ok v s => some (v, s.mem, s.toMeta)
    | .err _ _ => none) = rebaseCall sp
      (match sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
        (SvmState.ofMemMeta mem host) with
      | .ok v s => some (v, s.mem, s.toMeta)
      | .err _ _ => none)
  rw [cpi_step_rebase]
  cases sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
    (SvmState.ofMemMeta mem host)
  all_goals rfl

/-- Semantic premise for extending the cursor lift to a syscall. This concerns
identical memory only; scratch framing remains a separate obligation. -/
def CursorIndependent (sym : String) : Prop :=
  ∀ (args : Args) (mem : Memory) (host : SvmMeta) (sp : UInt64),
    solanaSyscallSem.call sym args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call sym args mem host)

theorem vault_syscalls_cursor_independent (sym : String)
    (hs : sym = "sol_get_rent_sysvar" ∨ sym = "sol_try_find_program_address" ∨
      sym = "sol_invoke_signed_c") : CursorIndependent sym := by
  rcases hs with rfl | rfl | rfl
  · exact VaultV1.Proofs.CompilerRent.rent_syscall_rebase
  · exact CompilerSyscalls.pda_syscall_rebase
  · exact cpi_syscall_rebase

/-- The source evaluator can lift an external call from its proved semantic
cursor premise, without adding its name to a trusted whitelist. -/
theorem extern_rhs_rebase (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv) (mc : MonoMach)
    (sp : UInt64) (sym : String) (args : List MonoAtom) (hs : CursorIndependent sym) :
    evalRhs m ro env (rebaseMach sp mc) (.externCall sym args) =
      rebaseRhs sp (evalRhs m ro env mc (.externCall sym args)) := by
  simp only [evalRhs]
  split
  · rfl
  · split
    · rfl
    · rw [show (rebaseMach sp mc).mem = mc.mem from rfl,
        show (rebaseMach sp mc).host = { mc.host with stackSp := sp } from rfl, hs]
      cases solanaSyscallSem.call sym _ mc.mem mc.host with
      | none => rfl
      | some result =>
        rcases result with ⟨rv, mem, host⟩
        rfl

/-- Actual source-step cursor rebasing for the three Vault syscall kinds;
this is usable by a future proved checker extension, but changes no checker. -/
theorem extern_step_rebase {m : MonoProgram} {ro : MonoRodata}
    {dst : MonoVar} {sym : String} {args : List MonoAtom} {body : MonoCode}
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {t : MonoState}
    (sp : UInt64) (hs : CursorIndependent sym)
    (h : MonoStep m ro (.running (.letBind dst (.externCall sym args) body) env k mc) t) :
    MonoStep m ro (.running (.letBind dst (.externCall sym args) body) env k (rebaseMach sp mc))
      (rebaseState sp t) := by
  cases h with
  | letVal he =>
    apply MonoStep.letVal
    rw [extern_rhs_rebase _ _ _ _ _ _ _ hs, he]
    rfl
  | letCall he =>
    apply MonoStep.letCall
    rw [extern_rhs_rebase _ _ _ _ _ _ _ hs, he]
    rfl
  | letTrap he =>
    apply MonoStep.letTrap
    rw [extern_rhs_rebase _ _ _ _ _ _ _ hs, he]
    rfl

end VaultV1.Proofs.CompilerCpi
