import VaultV1.Proofs.MachinePdaLocalLengths
import VaultV1.Proofs.MachineRegisterSites

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaLocalRegisters
open ArtifactMachine

def scanRaw (fs : List NarrowFact) : List Stmt → List (Stmt × List NarrowFact)
  | [] => []
  | s :: rest => (s, fs) :: scanRaw (transferNarrowStmt fs s) rest

def required : Stmt → List NarrowFact
  | .storeStack .b8 off src =>
      if (off == -368 || off == -352) && src == 496 then [.stackBase 496 (-392)]
      else if off == -256 && src == 533 then [.stackBase 533 (-264)]
      else []
  | .syscall _ "sol_try_find_program_address" args =>
      if args == #[503,323,445,505,501] then [.stackBase 496 (-392)]
      else if args == #[534,209,212,535,536] then [.stackBase 533 (-264)]
      else []
  | _ => []

theorem checked : program.entry.blocks.toList.all (fun b =>
    (scanRaw [] b.stmts.toList).all (fun (s,fs) => (required s).all fs.contains)) = true := by
  decide +kernel

def Holds (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧
      NarrowFactsHold (pre.foldl transferNarrowStmt []) ir

private theorem advance {d s rest ir post}
    (held : Holds d (.stmts (s :: rest)) ir)
    (effect : ∀ fs, NarrowFactsHold fs ir →
      NarrowFactsHold (transferNarrowStmt fs s) post) :
    Holds d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (pre.foldl transferNarrowStmt []) state

theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds depth loc ir := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      exact Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp,
        by intro fact member; cases member⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun fs held => transferNarrow_sound held run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fs held => hostNarrow_sound held)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fs held => hostNarrow_sound held)
  | jump => exact Or.inr trivial

private theorem scanRaw_prefix (fs : List NarrowFact) (pre : List Stmt)
    (s : Stmt) (rest : List Stmt) :
    (s, pre.foldl transferNarrowStmt fs) ∈ scanRaw fs (pre ++ s :: rest) := by
  induction pre generalizing fs with
  | nil => exact List.mem_cons_self
  | cons h pre ih => exact List.mem_cons_of_mem _ (ih (transferNarrowStmt fs h))

theorem reached_required_stmt {x : LowerObservation.Input} {f fc saved ir env s rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (s :: rest)) ir env) :
    NarrowFactsHold (required s) ir := by
  rcases reached reach with nonzero | ⟨b, member, pre, equation, known⟩
  · exact False.elim (nonzero rfl)
  · have site := scanRaw_prefix [] pre s rest
    rw [← equation] at site
    have allBlock := List.all_eq_true.mp checked b member
    have allStmt := List.all_eq_true.mp allBlock _ site
    intro fact present
    exact known fact (List.contains_iff_mem.mp
      (List.all_eq_true.mp allStmt fact present))

theorem reached_required {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env) :
    NarrowFactsHold (required (.syscall dst "sol_try_find_program_address" args)) ir := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  exact reached_required_stmt reach

theorem multisig_namespace_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    ir.vregs 496 = x.initStackSp - 392 := by
  have known := reached_required reach (.stackBase 496 (-392)) (by simp [required])
  change ir.vregs 496 = ir.stackPtr + signExt16 (-392) at known
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at known
  simpa only [show signExt16 (-392) = -(392 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using known

theorem vault_namespace_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    ir.vregs 533 = x.initStackSp - 264 := by
  have known := reached_required reach (.stackBase 533 (-264)) (by simp [required])
  change ir.vregs 533 = ir.stackPtr + signExt16 (-264) at known
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at known
  simpa only [show signExt16 (-264) = -(264 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using known

end VaultV1.Proofs.MachinePdaLocalRegisters
