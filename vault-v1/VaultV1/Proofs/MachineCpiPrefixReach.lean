import VaultV1.Proofs.MachineCpiMarshallingReach

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiPrefixReach
open ArtifactMachine MachineCpiMarshalling

/-- Prefix composition for the actual IR evaluator, at unchanged helper fuel. -/
theorem eval_append (fuel : Nat) (pre suffix : List Stmt) (ir : IRState) (env : SvmMeta) :
    evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel (pre ++ suffix) ir env =
      (evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel pre ir env).bind
        (fun p => evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel suffix p.1 p.2) := by
  induction pre generalizing ir env with
  | nil => simp only [List.nil_append, evalIRProgStmts_nil, Option.bind_some]
  | cons s pre ih =>
    rw [List.cons_append, evalIRProgStmts_cons_eq, evalIRProgStmts_cons_eq]
    cases s <;> dsimp only
    all_goals repeat' first | split | simp only [Option.bind_none] | exact ih _ _

/-- Only the two exact, terminating marshalling helpers are admitted here. -/
def supported : Stmt → Bool
  | .syscall .. => false
  | .call dst name args => dst == none &&
      ((name == "fn_3_" && args == #[570,5]) || (name == "fn_4_" && args == #[565,212]))
  | _ => true

private theorem single_plain {s : Stmt} {ir post : IRState} (env : SvmMeta)
    (run : evalIRStmt s ir = some post) :
    evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem 1 [s] ir env = some (post,env) := by
  rw [evalIRProgStmts_cons_eq]
  cases s <;> simp_all only [evalIRStmt, evalIRProgStmts_nil]
  all_goals cases run

private theorem single_call {dst name args ir env hf fuel rv mem final}
    (allowed : supported (.call dst name args) = true)
    (found : findHelper? program.helpers.toList name = some hf)
    (run : evalIRProgBlocks program solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted rv mem final) :
    evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem 1 [.call dst name args] ir env =
      some (retState ir dst rv mem, final) := by
  have choices : dst = none ∧ ((name = "fn_3_" ∧ args = #[570,5]) ∨
      (name = "fn_4_" ∧ args = #[565,212])) := by simpa [supported] using allowed
  rcases choices with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rw [MachineWriteInfoExecution.actual_helper] at found
    cases found
    have result := MachineWriteInfoExecution.returns (ir.vregs 570) (ir.vregs 5)
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel rv mem final run
    rcases result with ⟨rfl,rfl,rfl⟩
    simp +decide [evalIRProgStmts_cons_eq, MachineWriteInfoExecution.actual_helper,
      MachineWriteInfoExecution.execute_one, evalIRProgStmts_nil, retState]
  · rw [MachinePubkeyCopyExecution.actual_helper] at found
    cases found
    have result := MachinePubkeyCopyExecution.returns (ir.vregs 565) (ir.vregs 212)
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel rv mem final run
    rcases result with ⟨rfl,rfl,rfl⟩
    simp +decide [evalIRProgStmts_cons_eq, MachinePubkeyCopyExecution.actual_helper,
      MachinePubkeyCopyExecution.execute_one, evalIRProgStmts_nil, retState]

/-- A reached suffix retains its actual originating block and exact prefix
execution. Unsupported prefixes are not used to conclude any execution fact. -/
def Holds (x : LowerObservation.Input) (f : Func) (fc : FuncCert)
    (d : Nat) (saved : List (UInt64 × Nat × Nat)) (loc : Location)
    (ir : IRState) (env : SvmMeta) : Prop := d ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ start host pre,
      Reach program entryCert helperCerts x f fc 0 saved (.block b.id) start host ∧
      b.stmts.toList = pre ++ ss ∧
      (pre.all supported = true → evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem
        1 pre start host = some (ir,env))

private theorem advance {x f fc d saved s rest ir env post final}
    (held : Holds x f fc d saved (.stmts (s :: rest)) ir env)
    (step : supported s = true → evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem
      1 [s] ir env = some (post,final)) :
    Holds x f fc d saved (.stmts rest) post final := by
  rcases held with nonzero | ⟨b,member,start,host,pre,reached,equation,run⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b,member,start,host,pre ++ [s],reached,?_,?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · intro allowed
      have both : pre.all supported = true ∧ supported s = true := by simpa using allowed
      rw [eval_append, run both.1, Option.bind_some]
      exact step both.2

theorem reached {x : LowerObservation.Input} {f fc d saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc d saved loc ir env) :
    Holds x f fc d saved loc ir env := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func,_,_,_,_⟩ | ⟨_,_,depthOne,_,_,_⟩
        · exact func
        · omega
      subst f
      have id : b.id = bid := by
        have selected := List.find?_some (p := fun block : Block => block.id == bid) found
        simpa using selected
      refine Or.inr ⟨b,List.mem_of_find?_eq_some found,ir,env,[],?_,by simp,?_⟩
      · simpa only [id] using previous
      · intro _; exact evalIRProgStmts_nil _ _ _ _ _
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun _ => single_plain env run)
  | @syscall f fc d saved dst sym args rest ir env rv mem final previous run ih =>
    exact advance ih (fun impossible => by simp [supported] at impossible)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem final previous found arity run ih =>
    exact advance ih (fun allowed => single_call allowed found run)
  | jump => exact Or.inr trivial

/-- Before the unique unsupported final statement, the actual prefix is fixed. -/
private theorem split_prefix (known pre : List Stmt) (site : Stmt) (rest : List Stmt)
    (allowed : known.all supported = true) (unsupported : supported site = false)
    (equation : known ++ [site] = pre ++ site :: rest) : pre = known ∧ rest = [] := by
  induction known generalizing pre with
  | nil =>
    cases pre with
    | nil => simpa using equation.symm
    | cons a pre =>
      have length := congrArg List.length equation
      simp only [List.nil_append, List.length_cons, List.length_nil, List.length_append] at length
      omega
  | cons a known ih =>
    have first : supported a = true := (Bool.and_eq_true_iff.mp allowed).1
    have tail : known.all supported = true := (Bool.and_eq_true_iff.mp allowed).2
    cases pre with
    | nil =>
      have same : a = site := (List.cons.inj equation).1
      rw [same, unsupported] at first
      cases first
    | cons b pre =>
      obtain ⟨rfl, eq⟩ := List.cons.inj equation
      obtain ⟨rfl,rfl⟩ := ih pre tail eq
      exact ⟨rfl,rfl⟩

private theorem block_identity (b : Block) (member : b ∈ program.entry.blocks.toList) :
    (b.id = 304 → b = MachineCpiRouteCertificate.allocateBlock) ∧
      (b.id = 311 → b = MachineCpiRouteCertificate.assignBlock) := by
  have checked : program.entry.blocks.toList.all (fun b =>
      (if b.id == 304 then b == MachineCpiRouteCertificate.allocateBlock else true) &&
      (if b.id == 311 then b == MachineCpiRouteCertificate.assignBlock else true)) = true := by
    decide +kernel
  have selected := List.all_eq_true.mp checked b member
  constructor
  · intro id
    simpa [id] using (Bool.and_eq_true_iff.mp selected).1
  · intro id
    simpa [id] using (Bool.and_eq_true_iff.mp selected).2

/-- Every reached native CPI has an actually reached marshalling block and its
executed prefix. No source-image or eventual syscall-success premise is needed. -/
theorem cpi_origin {x : LowerObservation.Input} {f fc d saved ir env dst args rest}
    (reach : Reach program entryCert helperCerts x f fc d saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    (∃ start host, dst = some 576 ∧ args = #[557,570,17,561,17] ∧ Reach program entryCert helperCerts x f fc 0 saved (.block 304) start host ∧
      evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem 1 allocatePrefix start host = some (ir,env)) ∨
    (∃ start host, dst = some 591 ∧ args = #[557,570,17,561,17] ∧ Reach program entryCert helperCerts x f fc 0 saved (.block 311) start host ∧
      evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem 1 assignPrefix start host = some (ir,env)) := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  rcases reached reach with impossible | ⟨b,member,start,host,pre,origin,equation,run⟩
  · exact False.elim (impossible zero)
  · have present : Stmt.syscall dst "sol_invoke_signed_c" args ∈ b.stmts.toList := by
      rw [equation]; simp
    rcases MachineCpiRouteCertificate.cpi_block b member dst args present with allocate | assign
    · have beq := (block_identity b member).1 allocate
      have shape := MachineCpiMarshalling.allocate_actual
      rw [beq] at equation
      have last : dst = some 576 ∧ args = #[557,570,17,561,17] := by
        rw [beq, shape] at present
        simpa [allocatePrefix] using present
      rcases last with ⟨rfl,rfl⟩
      have segment := split_prefix allocatePrefix pre _ rest (by decide) rfl (shape.symm.trans equation)
      rcases segment with ⟨rfl,_⟩
      exact Or.inl ⟨start,host,rfl,rfl,by simpa only [allocate] using origin,run (by decide)⟩
    · have beq := (block_identity b member).2 assign
      have shape := MachineCpiMarshalling.assign_actual
      rw [beq] at equation
      have last : dst = some 591 ∧ args = #[557,570,17,561,17] := by
        rw [beq, shape] at present
        simpa [assignPrefix] using present
      rcases last with ⟨rfl,rfl⟩
      have segment := split_prefix assignPrefix pre _ rest (by decide) rfl (shape.symm.trans equation)
      rcases segment with ⟨rfl,_⟩
      exact Or.inr ⟨start,host,rfl,rfl,by simpa only [assign] using origin,run (by decide)⟩

/-- Source memory and host metadata are now derived at every reached native
creation CPI. Source-state validity and the native-input relation remain separate. -/
theorem reached_source_image {x : LowerObservation.Input} {f fc d saved ir env dst args rest}
    (reach : Reach program entryCert helperCerts x f fc d saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    (∃ start host, Reach program entryCert helperCerts x f fc 0 saved (.block 304) start host ∧
      ir.mem = (Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
        (Verify.accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)).mem ∧ env = host) ∨
    (∃ start host, Reach program entryCert helperCerts x f fc 0 saved (.block 311) start host ∧
      ir.mem = (Create.assignmentState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
        (Verify.accPtr x.ptr [] 0) (start.vregs 212) (start.vregs 534) (x.initStackSp - 168)).mem ∧ env = host) := by
  rcases cpi_origin reach with ⟨start,host,_,_,origin,run⟩ | ⟨start,host,_,_,origin,run⟩
  · exact Or.inl ⟨start,host,origin,MachineCpiMarshallingReach.allocate_from_reached_block origin 0 ir env run⟩
  · exact Or.inr ⟨start,host,origin,MachineCpiMarshallingReach.assign_from_reached_block origin 0 ir env run⟩

end VaultV1.Proofs.MachineCpiPrefixReach
