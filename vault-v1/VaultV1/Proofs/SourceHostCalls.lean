import VaultV1.Proofs.SourceRent
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs
namespace VaultV1.Proofs.SourceHostCalls

/-- The actual PDA runtime result is preserved by extracted syscall semantics. -/
theorem pda_ok (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v1 v2 v3 v4 v5 : MonoVar) (a1 a2 a3 a4 a5 : UInt64)
    (s t : SvmState) (sp rc : UInt64)
    (h1 : env.vars v1 = some (.scalar a1)) (h2 : env.vars v2 = some (.scalar a2))
    (h3 : env.vars v3 = some (.scalar a3)) (h4 : env.vars v4 = some (.scalar a4))
    (h5 : env.vars v5 = some (.scalar a5))
    (run : sysTryFindProgramAddress a1 a2 a3 a4 a5 s = .ok rc t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩
      (.externCall "sol_try_find_program_address" [.var v1, .var v2, .var v3, .var v4, .var v5]) =
      .val (.scalar rc) ⟨t.mem, t.toMeta, sp⟩ := by
  simp only [evalRhs, evalAtoms, evalAtom, h1, h2, h3, h4, h5, sysArgs]
  change (match (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

/-- The actual PDA runtime result is preserved by extracted syscall semantics. -/
theorem pda_abort (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v1 v2 v3 v4 v5 : MonoVar) (a1 a2 a3 a4 a5 : UInt64)
    (s t : SvmState) (sp rc : UInt64)
    (h1 : env.vars v1 = some (.scalar a1)) (h2 : env.vars v2 = some (.scalar a2))
    (h3 : env.vars v3 = some (.scalar a3)) (h4 : env.vars v4 = some (.scalar a4))
    (h5 : env.vars v5 = some (.scalar a5))
    (run : sysTryFindProgramAddress a1 a2 a3 a4 a5 s = .err rc t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩
      (.externCall "sol_try_find_program_address" [.var v1, .var v2, .var v3, .var v4, .var v5]) =
      .trap := by
  simp only [evalRhs, evalAtoms, evalAtom, h1, h2, h3, h4, h5, sysArgs]
  change (match (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

/-- The actual CPI runtime result is preserved by extracted syscall semantics. -/
theorem cpi_ok (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v1 v2 v3 v4 v5 : MonoVar) (a1 a2 a3 a4 a5 : UInt64)
    (s t : SvmState) (sp rc : UInt64)
    (h1 : env.vars v1 = some (.scalar a1)) (h2 : env.vars v2 = some (.scalar a2))
    (h3 : env.vars v3 = some (.scalar a3)) (h4 : env.vars v4 = some (.scalar a4))
    (h5 : env.vars v5 = some (.scalar a5))
    (run : sysInvokeSignedC a1 a2 a3 a4 a5 s = .ok rc t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩
      (.externCall "sol_invoke_signed_c" [.var v1, .var v2, .var v3, .var v4, .var v5]) =
      .val (.scalar rc) ⟨t.mem, t.toMeta, sp⟩ := by
  simp only [evalRhs, evalAtoms, evalAtom, h1, h2, h3, h4, h5, sysArgs]
  change (match (match sysInvokeSignedC a1 a2 a3 a4 a5 (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

/-- The actual CPI runtime result is preserved by extracted syscall semantics. -/
theorem cpi_abort (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (v1 v2 v3 v4 v5 : MonoVar) (a1 a2 a3 a4 a5 : UInt64)
    (s t : SvmState) (sp rc : UInt64)
    (h1 : env.vars v1 = some (.scalar a1)) (h2 : env.vars v2 = some (.scalar a2))
    (h3 : env.vars v3 = some (.scalar a3)) (h4 : env.vars v4 = some (.scalar a4))
    (h5 : env.vars v5 = some (.scalar a5))
    (run : sysInvokeSignedC a1 a2 a3 a4 a5 s = .err rc t) :
    evalRhs m ro env ⟨s.mem, s.toMeta, sp⟩
      (.externCall "sol_invoke_signed_c" [.var v1, .var v2, .var v3, .var v4, .var v5]) =
      .trap := by
  simp only [evalRhs, evalAtoms, evalAtom, h1, h2, h3, h4, h5, sysArgs]
  change (match (match sysInvokeSignedC a1 a2 a3 a4 a5 (SvmState.ofMemMeta s.mem s.toMeta) with
    | .ok r u => some (r, u.mem, u.toMeta)
    | .err _ _ => none) with
    | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, sp⟩
    | none => .trap) = _
  rw [SvmState.ofMemMeta_toMeta, run]

end VaultV1.Proofs.SourceHostCalls
