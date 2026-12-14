import VaultV1.Proofs.MachineRentRegister
import VaultV1.Proofs.MachineRentSite

open LeanSVM LeanSVM.Compiler
open LowerObservation ProgramRefinement ProgramCallRefinement LowerProofs CompileProofs
  CertifiedAdmissibility LowerSyscallFraming
namespace VaultV1.Proofs.MachineRentReach
open ArtifactMachine MachineRentRegister MachineRentRegisterStatic MachineSyscallInventory

private abbrev ptr (x : Input) : UInt64 :=
  x.initStackSp + LeanSVM.Compiler.Proofs.signExt16 (-448)

private def Anchor (x : Input) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ ir.vregs 2 = ptr x ∨
  loc = .block 0 ∨ loc = .stmts (program.entry.blocks[0]!).stmts.toList

private theorem first_head (s : Stmt) (rest : List Stmt)
    (same : s :: rest = (program.entry.blocks[0]!).stmts.toList) :
    s = .stackAddr 2 (-448) := by
  have heads := congrArg List.head? same
  simpa [initial_definition.2] using heads

private theorem current_statement {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env) :
    ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList := by
  obtain ⟨b, member, pre, eq⟩ := reached_origin reach
  refine ⟨b, member, ?_⟩
  rw [eq]
  simp

private theorem entry_at_zero {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env)
    (zero : depth = 0) : f = program.entry ∧ ir.stackPtr = x.initStackSp := by
  rcases MachineReach.shape reach with ⟨func, _, _, _, stack⟩ |
    ⟨_, _, helperDepth, _, _, _⟩
  · exact ⟨func, stack⟩
  · omega

private theorem other_entry_statement {x : Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (s :: rest)) ir env)
    (different : s ≠ .stackAddr 2 (-448)) : s.defReg? ≠ some 2 := by
  obtain ⟨func, _⟩ := entry_at_zero reach rfl
  obtain ⟨b, member, statement⟩ := current_statement reach
  rw [func] at member
  exact other_statement_preserves b member s statement different

private theorem executes_first (x : Input) (ir post : IRState)
    (stack : ir.stackPtr = x.initStackSp)
    (run : evalIRStmt (.stackAddr 2 (-448)) ir = some post) :
    post.vregs 2 = ptr x := by
  simp only [evalIRStmt, Option.some.injEq] at run
  subst post
  simp [ptr, stack, IRState.setVReg_same]

private theorem found_id (f : Func) (bid : BlockId) (b : Block)
    (found : findBlock? f.blocks.toList bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true := by
    apply List.find?_some (p := fun block : Block => block.id == bid)
    exact found
  simpa using filtered

theorem anchor {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location} {ir : IRState} {env : SvmMeta}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Anchor x depth loc ir := by
  induction reach with
  | entry =>
    exact Or.inr (Or.inr (Or.inl rfl))
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · have ⟨func, _⟩ := entry_at_zero previous zero
      subst f
      rcases ih with nonzero | value | atBlock | atFirst
      · exact False.elim (nonzero zero)
      · exact Or.inr (Or.inl value)
      · cases atBlock
        have beq := found_zero_is_first b found
        exact Or.inr (Or.inr (Or.inr (by simp [beq])))
      · cases atFirst
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      have ⟨_, stack⟩ := entry_at_zero previous rfl
      rcases ih with nonzero | value | atBlock | atFirst
      · exact False.elim (nonzero rfl)
      · by_cases initial : s = .stackAddr 2 (-448)
        · subst s
          exact Or.inr (Or.inl (executes_first x ir post stack run))
        · have absent := other_entry_statement previous initial
          have preserved := LowerProofs.evalIRStmt_vreg_of_defReg_ne s ir post 2 absent run
          exact Or.inr (Or.inl (preserved.trans value))
      · cases atBlock
      · have same : s :: rest = (program.entry.blocks[0]!).stmts.toList := by
          injection atFirst with same
        have first := first_head s rest same
        subst s
        exact Or.inr (Or.inl (executes_first x ir post stack run))
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | value | atBlock | atFirst
      · exact False.elim (nonzero rfl)
      · have different : Stmt.syscall dst sym args ≠ .stackAddr 2 (-448) := by
          intro impossible
          cases impossible
        have absent := other_entry_statement previous different
        have dstNe : dst ≠ some 2 := by simpa only [Stmt.defReg?] using absent
        exact Or.inr (Or.inl ((return_preserves ir dst rv mem' dstNe).trans value))
      · cases atBlock
      · have same : Stmt.syscall dst sym args :: rest =
            (program.entry.blocks[0]!).stmts.toList := by
          injection atFirst
        have first := first_head _ _ same
        cases first
    · exact Or.inl zero
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | value | atBlock | atFirst
      · exact False.elim (nonzero rfl)
      · have different : Stmt.call dst name args ≠ .stackAddr 2 (-448) := by
          intro impossible
          cases impossible
        have absent := other_entry_statement previous different
        have dstNe : dst ≠ some 2 := by simpa only [Stmt.defReg?] using absent
        exact Or.inr (Or.inl ((return_preserves ir dst rv mem' dstNe).trans value))
      · cases atBlock
      · have same : Stmt.call dst name args :: rest =
            (program.entry.blocks[0]!).stmts.toList := by
          injection atFirst
        have first := first_head _ _ same
        cases first
    · exact Or.inl zero
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have ⟨func, stack⟩ := entry_at_zero previous rfl
      subst f
      have bMember : b ∈ program.entry.blocks.toList := List.mem_of_find?_eq_some found
      have tbMember : tb ∈ program.entry.blocks.toList := List.mem_of_find?_eq_some target
      have afterEval : post.vregs 2 = ptr x := by
        by_cases initial : bid = 0
        · subst bid
          have first := first_block_run b found fuel ir post env env' run
          simpa [ptr, stack] using first
        · have bNotZero : b.id ≠ 0 := by
            have bId := found_id program.entry bid b found
            intro eq
            exact initial (bId.symm.trans eq)
          have absent : ∀ s ∈ b.stmts.toList, s.defReg? ≠ some 2 := by
            intro s member
            exact other_block_preserves b bMember bNotZero s member
          have preserved := statements_preserve program solanaSyscallSem fuel
            b.stmts.toList ir post env env' absent run
          rcases ih with nonzero | value | atBlock | atFirst
          · exact False.elim (nonzero rfl)
          · exact preserved.trans value
          · cases atBlock
            exact False.elim (initial rfl)
          · cases atFirst
      have params := block_parameter_absent tb tbMember
      exact Or.inr (Or.inl ((block_parameters_preserve post tb.params args params).trans afterEval))
    · exact Or.inl zero

/-- Every reached Rent call uses the actual entry stack workspace address. -/
theorem reached_rent_pointer {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_get_rent_sysvar" args :: rest)) ir env) :
    ir.vregs 2 = ptr x := by
  have entry := MachineReach.syscall_entry reach
  obtain ⟨_, _, dZero, _, _⟩ := entry
  have invariant := anchor reach
  rw [dZero] at invariant
  rcases invariant with nonzero | value | atBlock | atFirst
  · exact False.elim (nonzero rfl)
  · exact value
  · cases atBlock
  · have same : Stmt.syscall dst "sol_get_rent_sysvar" args :: rest =
        (program.entry.blocks[0]!).stmts.toList := by
      injection atFirst
    have first := first_head _ _ same
    cases first

private theorem pointer_arithmetic (sp : UInt64) :
    sp + LeanSVM.Compiler.Proofs.signExt16 (-448) = sp - 448 := by
  have offset : LeanSVM.Compiler.Proofs.signExt16 (-448) = -(448 : UInt64) := by
    decide +kernel
  rw [offset]
  exact UInt64.add_neg_eq_sub

theorem reached_rent_args {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_get_rent_sysvar" args :: rest)) ir env) :
    evalCallArgs ir args = (x.initStackSp - 448, 0, 0, 0, 0) := by
  have registers := MachineSyscallInventory.reached_rent_args reach
  subst args
  have pointer := reached_rent_pointer reach
  simp [evalCallArgs, pointer, ptr, pointer_arithmetic]

/-- The real reached Rent syscall has the full private-spill contract. -/
theorem reached_rent_spill_frame {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_get_rent_sysvar" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (machMem : Memory) (rv : UInt64) (post : Memory) (env' : SvmMeta)
    (agree : MemAgreeOutside (MachineFrameGeometry.privateRegion x.initStackSp)
      ir.mem machMem) :
    SpillFrame (MachineFrameGeometry.privateRegion x.initStackSp)
      (MachineFrameGeometry.privateRegion x.initStackSp)
      (fun mem => solanaSyscallSem.call "sol_get_rent_sysvar" (evalCallArgs ir args) mem env)
      ir.mem machMem rv post env' := by
  rw [reached_rent_args reach]
  exact MachineRentSite.spill_frame x.initStackSp room ir.mem machMem env rv post env' agree

end VaultV1.Proofs.MachineRentReach
