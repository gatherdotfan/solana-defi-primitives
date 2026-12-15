import VaultV1.Proofs.MachineReach

open LeanSVM LeanSVM.Compiler
open LowerObservation ProgramRefinement LowerProofs CompileProofs
namespace VaultV1.Proofs.MachineSyscallInventory
open ArtifactMachine
open LeanSVM.Compiler.CertifiedAdmissibility

/-- Enumerate every syscall in the actual optimized entry program, retaining
the originating block, symbol, and virtual argument registers. -/
noncomputable def syscallSites : List (BlockId × String × Array VReg) :=
  program.entry.blocks.toList.flatMap fun b =>
    b.stmts.toList.filterMap fun s =>
      match s with
      | .syscall _ sym args => some (b.id, sym, args)
      | _ => none

/-- This is a finite, kernel-checked inventory of the compiled program. It
does not assume that a reached argument register has a safe pointer value. -/
theorem exact_sites : syscallSites =
    [(61, "sol_get_rent_sysvar", #[2]),
     (197, "sol_get_rent_sysvar", #[2]),
     (288, "sol_try_find_program_address", #[503, 323, 445, 505, 501]),
     (294, "sol_try_find_program_address", #[503, 258, 445, 505, 501]),
     (298, "sol_try_find_program_address", #[534, 209, 212, 535, 536]),
     (304, "sol_invoke_signed_c", #[557, 570, 17, 561, 17]),
     (311, "sol_invoke_signed_c", #[557, 570, 17, 561, 17])] := by
  decide +kernel

def Origin (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∃ b ∈ f.blocks.toList, ∃ pre, b.stmts.toList = pre ++ ss

/-- Every reached statement suffix comes from a block of the active function.
This connects the finite inventory above to operational reachability. -/
theorem reached_origin {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Origin f loc := by
  induction reach with
  | entry => trivial
  | @body f fc d saved bid ir env b previous found ih =>
    exact ⟨b, List.mem_of_find?_eq_some found, [], by simp⟩
  | @plain f fc d saved s rest ir env post previous run ih =>
    obtain ⟨b, member, pre, eq⟩ := ih
    refine ⟨b, member, pre ++ [s], ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using eq
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    obtain ⟨b, member, pre, eq⟩ := ih
    refine ⟨b, member, pre ++ [.syscall dst sym args], ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using eq
  | callee => trivial
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    obtain ⟨b, member, pre, eq⟩ := ih
    refine ⟨b, member, pre ++ [.call dst name args], ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using eq
  | jump => trivial

/-- A reached syscall is one of the source statements in the certified entry
function. The exact seven-site list is checked by `exact_sites`. -/
theorem reached_site {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    ∃ b ∈ program.entry.blocks.toList,
      ∃ pre, b.stmts.toList = pre ++ (.syscall dst sym args :: rest) := by
  have entry := MachineReach.syscall_entry reach
  rcases entry with ⟨rfl, _, _, _, _⟩
  exact reached_origin reach

theorem reached_in_inventory {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    ∃ bid, (bid, sym, args) ∈ syscallSites := by
  obtain ⟨b, member, pre, eq⟩ := reached_site reach
  have statement : Stmt.syscall dst sym args ∈ b.stmts.toList := by
    rw [eq]
    simp
  refine ⟨b.id, ?_⟩
  unfold syscallSites
  apply List.mem_flatMap.mpr
  refine ⟨b, member, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨.syscall dst sym args, statement, rfl⟩

/-- No reached host call can use an unlisted syscall symbol. -/
theorem reached_symbol {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    sym = "sol_get_rent_sysvar" ∨ sym = "sol_try_find_program_address" ∨
      sym = "sol_invoke_signed_c" := by
  obtain ⟨bid, member⟩ := reached_in_inventory reach
  rw [exact_sites] at member
  simp at member
  rcases member with h | h | h | h | h | h | h
  all_goals simp_all

theorem reached_rent_args {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_get_rent_sysvar" args :: rest)) ir env) :
    args = #[2] := by
  obtain ⟨bid, member⟩ := reached_in_inventory reach
  rw [exact_sites] at member
  simp at member
  rcases member with h | h
  all_goals simp_all

theorem reached_pda_args_shape {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env) :
    args = #[503,323,445,505,501] ∨ args = #[503,258,445,505,501] ∨
      args = #[534,209,212,535,536] := by
  obtain ⟨bid, member⟩ := reached_in_inventory reach
  rw [exact_sites] at member
  simp at member
  rcases member with h | h | h
  all_goals simp_all

end VaultV1.Proofs.MachineSyscallInventory
