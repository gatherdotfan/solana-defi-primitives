import VaultV1.Proofs.SourceSummary
import VaultV1.Proofs.Rent

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs

namespace VaultV1.Proofs.SourceRent

theorem syscall_ok (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v : MonoVar) (p : Ptr) (s t : SvmState) (sp rc : UInt64)
    (lookup : env.vars v = some (.scalar p)) (run : sysGetRent p s = .ok rc t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩ (.externCall "sol_get_rent_sysvar" [.var v]) =
      .val (.scalar rc) ⟨t.mem, t.toMeta, sp⟩ := by
  simp only [evalRhs, evalAtoms, evalAtom, lookup, sysArgs]
  change (match (match sysGetRent p (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

/-- A real runtime abort stays a source-machine trap; it is not represented as a
normal nonzero program return. -/
theorem syscall_abort (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v : MonoVar) (p : Ptr) (s t : SvmState) (sp code : UInt64)
    (lookup : env.vars v = some (.scalar p)) (run : sysGetRent p s = .err code t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩ (.externCall "sol_get_rent_sysvar" [.var v]) =
      .trap := by
  simp only [evalRhs, evalAtoms, evalAtom, lookup, sysArgs]
  change (match (match sysGetRent p (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

end VaultV1.Proofs.SourceRent
