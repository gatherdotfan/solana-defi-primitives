import VaultV1.Proofs.MachinePdaRouteCertificate

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaRouteExecution
open ArtifactMachine

/-- A successful evaluation of an ordinary statement prefix exposes the
corresponding actual Reach state at the following statement. -/
theorem plain_prefix {x : LowerObservation.Input} {f fc depth saved}
    (fuel : Nat) (pre suffix : List Stmt) (ir post : IRState)
    (env final : SvmMeta)
    (ordinary : ∀ s ∈ pre, leafStatement s = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (pre ++ suffix)) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (pre ++ suffix) ir env = some (post,final)) :
    ∃ middle, Reach program entryCert helperCerts x f fc depth saved
      (.stmts suffix) middle env ∧
      evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel suffix
        middle env = some (post,final) := by
  induction pre generalizing ir with
  | nil => exact ⟨ir, by simpa using reach, by simpa using run⟩
  | cons s pre ih =>
    have first := ordinary s (List.mem_cons_self ..)
    have tail : ∀ t ∈ pre, leafStatement t = true :=
      fun t member => ordinary t (List.mem_cons_of_mem _ member)
    rw [List.cons_append, evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [leafStatement] at first
    | call => simp [leafStatement] at first
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i next stepRun
        have nextReach : Reach program entryCert helperCerts x f fc depth saved
            (.stmts (pre ++ suffix)) next env := by
          apply Reach.plain (by simpa only [List.cons_append] using reach)
          exact stepRun
        exact ih _ tail nextReach run

noncomputable def firstBlock : Block :=
  (findBlock? program.entry.blocks.toList 288).getD default

theorem actual_first : findBlock? program.entry.blocks.toList 288 = some firstBlock := by
  decide +kernel

theorem first_shape : firstBlock.stmts.toList =
    firstBlock.stmts.toList.take 22 ++
      [.syscall (some 517) "sol_try_find_program_address" #[503,323,445,505,501],
        .constImm 519 60129542144] ∧
    (firstBlock.stmts.toList.take 22).all leafStatement = true := by
  decide +kernel

theorem first_block_output {x : LowerObservation.Input} {ir env}
    {fuel : Nat} {post : IRState} {final : SvmMeta}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.block 288) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      firstBlock.stmts.toList ir env = some (post,final)) :
    loadBytes post.mem (x.initStackSp - 368) .b8 = x.initStackSp - 392 ∧
    loadBytes post.mem (x.initStackSp - 360) .b8 = 8 := by
  let pre := firstBlock.stmts.toList.take 22
  let suffix : List Stmt :=
    [.syscall (some 517) "sol_try_find_program_address" #[503,323,445,505,501],
      .constImm 519 60129542144]
  have shape : firstBlock.stmts.toList = pre ++ suffix := first_shape.1
  have ordinary : ∀ s ∈ pre, leafStatement s = true :=
    List.all_eq_true.mp first_shape.2
  have atBody : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.stmts (pre ++ suffix)) ir env := by
    have body := Reach.body reach actual_first
    simpa only [shape] using body
  have full : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (pre ++ suffix) ir env = some (post,final) := by
    simpa only [shape] using run
  obtain ⟨middle, atCall, suffixRun⟩ :=
    plain_prefix fuel pre suffix ir post env final ordinary atBody full
  rw [evalIRProgStmts_cons_eq] at suffixRun
  dsimp only at suffixRun
  split at suffixRun
  · cases suffixRun
  · rename_i rv mem host hostRun
    have hostRun' : solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs middle #[503,323,445,505,501]) middle.mem env =
          some (rv,mem,host) := hostRun
    have words := MachinePdaDescriptorAfterFirst.namespace_words_after_first
      room atCall hostRun'
    rw [evalIRProgStmts_cons_eq] at suffixRun
    simp only [evalIRStmt] at suffixRun
    rw [evalIRProgStmts_nil] at suffixRun
    cases suffixRun
    simpa only [IRState.setVReg_mem, IRState.setMem_mem] using words

def Good (x : LowerObservation.Input) (ir : IRState) : Prop :=
  loadBytes ir.mem (x.initStackSp - 368) .b8 = x.initStackSp - 392 ∧
  loadBytes ir.mem (x.initStackSp - 360) .b8 = 8

def phase (bid : BlockId) : Bool := [290,292,294].contains bid

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem jump_successor {term : Term} {ir : IRState}
    {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) :
    target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

private theorem bind_good (x : LowerObservation.Input) (ir : IRState)
    (params args : Array VReg) (good : Good x ir) :
    Good x (LowerProofs.bindBlockParams params args ir) := by
  simpa only [Good, LowerProofs.bindBlockParams, bindParallelVals_mem] using good

theorem reached_blocks {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => phase bid = true → Good x ir
      | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (by simp [phase])
  | body => exact Or.inr trivial
  | plain => exact Or.inr trivial
  | syscall => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | resume => exact Or.inr trivial
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have shape : f = program.entry ∧ fc = entryCert ∧ saved = [] := by
        rcases MachineReach.shape previous with ⟨func, cert, _, frames, _⟩ |
            ⟨_, _, helperDepth, _, _, _⟩
        · exact ⟨func, cert, frames⟩
        · omega
      rcases shape with ⟨func, cert, frames⟩
      subst f
      subst fc
      subst saved
      apply Or.inr
      intro active
      have member : b ∈ program.entry.blocks.toList := List.mem_of_find?_eq_some found
      have edge := MachinePdaRouteCertificate.incoming b member tgt (jump_successor jump)
      have targetGood (good : Good x post) : Good x (bindBlockParams tb.params args post) :=
        bind_good x post tb.params args good
      have selection : tgt = 290 ∨ tgt = 292 ∨ tgt = 294 := by
        simpa [phase] using active
      rcases selection with first | second | third
      · have predecessor : b.id = 288 := edge.1 first
        have bidEq : bid = 288 := (found_id found).symm.trans predecessor
        subst bid
        have blockEq : b = firstBlock := by
          rw [actual_first] at found
          exact Option.some.inj found |>.symm
        subst b
        exact targetGood (first_block_output room previous run)
      · have predecessor : b.id = 290 := edge.2.1 second
        have bidEq : bid = 290 := (found_id found).symm.trans predecessor
        subst bid
        rcases ih with nonzero | prior
        · exact False.elim (nonzero rfl)
        · have good := prior (by decide)
          have mem := MachinePdaInterveningBlocks.block_memory member
            (Or.inl predecessor) run
          exact targetGood (by simpa only [Good, mem] using good)
      · have predecessor : b.id = 292 := edge.2.2 third
        have bidEq : bid = 292 := (found_id found).symm.trans predecessor
        subst bid
        rcases ih with nonzero | prior
        · exact False.elim (nonzero rfl)
        · have good := prior (by decide)
          have mem := MachinePdaInterveningBlocks.block_memory member
            (Or.inr predecessor) run
          exact targetGood (by simpa only [Good, mem] using good)
    · exact Or.inl zero

private theorem good_plain (x : LowerObservation.Input) (s : Stmt)
    (ir post : IRState) (stack : ir.stackPtr = x.initStackSp)
    (good : Good x ir)
    (safe0 : MachinePdaSecondPrefixFrame.safe (-368) s = true)
    (safe8 : MachinePdaSecondPrefixFrame.safe (-360) s = true)
    (run : evalIRStmt s ir = some post) : Good x post := by
  have frame0 := MachinePdaSecondPrefixFrame.safe_step (-368) s ir post safe0 run
  have frame8 := MachinePdaSecondPrefixFrame.safe_step (-360) s ir post safe8 run
  have postStack := LowerNarrowMask.evalIRStmt_stackPtr_eq s ir post run
  have first : loadBytes post.mem (x.initStackSp - 368) .b8 =
      loadBytes ir.mem (x.initStackSp - 368) .b8 := by
    simpa only [postStack, stack,
      show signExt16 (-368) = -(368 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using frame0
  have second : loadBytes post.mem (x.initStackSp - 360) .b8 =
      loadBytes ir.mem (x.initStackSp - 360) .b8 := by
    simpa only [postStack, stack,
      show signExt16 (-360) = -(360 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using frame8
  exact ⟨first.trans good.1, second.trans good.2⟩

private theorem custody_host_preserves {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest rv post env'}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env)
    (good : Good x ir)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (evalCallArgs ir #[503,258,445,505,501]) ir.mem env =
        some (rv,post,env')) :
    Good x (retState ir dst rv post) := by
  have args := MachinePdaCpiArgs.reached_custody_args reach
  rw [args] at run
  have preserve0 := MachinePdaDescriptorCarry.squads_descriptor_word_preserved
    x.initStackSp (x.initStackSp - 368) 4 (x.initStackSp - 424)
    room ir.mem env rv post env' run 0 (by decide)
  have preserve8 := MachinePdaDescriptorCarry.squads_descriptor_word_preserved
    x.initStackSp (x.initStackSp - 368) 4 (x.initStackSp - 424)
    room ir.mem env rv post env' run 8 (by decide)
  have base0 : x.initStackSp - 368 + UInt64.ofNat 0 = x.initStackSp - 368 := by simp
  have base8 : x.initStackSp - 368 + UInt64.ofNat 8 = x.initStackSp - 360 := by
    simp only [UInt64.reduceOfNat, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  rw [base0] at preserve0
  rw [base8] at preserve8
  have output : loadBytes post (x.initStackSp - 368) .b8 = x.initStackSp - 392 ∧
      loadBytes post (x.initStackSp - 360) .b8 = 8 :=
    ⟨preserve0.trans good.1, preserve8.trans good.2⟩
  cases dst <;> simpa only [Good, retState, IRState.setVReg_mem, IRState.setMem_mem] using output

def RouteHolds (x : LowerObservation.Input) (depth : Nat)
    (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block bid => phase bid = true → Good x ir
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (b.id = 294 → Good x ir)

theorem reached_route {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    RouteHolds x depth loc ir := by
  induction reach with
  | entry => exact Or.inr (by simp [phase])
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
      intro id
      have prior := reached_blocks room previous
      rcases prior with nonzero | atBlock
      · exact False.elim (nonzero rfl)
      · apply atBlock
        rw [← found_id found]
        simp [phase, id]
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | ⟨b,member,pre,equation,goodIf⟩
      · exact False.elim (nonzero rfl)
      · refine Or.inr ⟨b,member,pre ++ [s], ?_, ?_⟩
        · simpa only [List.append_assoc, List.singleton_append] using equation
        · intro id
          have present : s ∈ b.stmts.toList := by rw [equation]; simp
          have allowed := MachinePdaSecondPrefixFrame.allowed_at member id s present
          obtain ⟨safe0,safe8⟩ := MachinePdaSecondPrefixFrame.allowed_plain allowed run
          have stack : ir.stackPtr = x.initStackSp := by
            rcases MachineReach.shape previous with ⟨_, _, _, _, stack⟩ |
                ⟨_, _, helperDepth, _, _, _⟩
            · exact stack
            · omega
          exact good_plain x s ir post stack (goodIf id) safe0 safe8 run
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | ⟨b,member,pre,equation,goodIf⟩
      · exact False.elim (nonzero rfl)
      · refine Or.inr ⟨b,member,pre ++ [.syscall dst sym args], ?_, ?_⟩
        · simpa only [List.append_assoc, List.singleton_append] using equation
        · intro id
          have present : Stmt.syscall dst sym args ∈ b.stmts.toList := by
            rw [equation]; simp
          have allowed := MachinePdaSecondPrefixFrame.allowed_at member id
            (.syscall dst sym args) present
          have selected : sym = "sol_try_find_program_address" ∧
              args = #[503,258,445,505,501] := by
            simpa [MachinePdaSecondPrefixFrame.allowed] using allowed
          rcases selected with ⟨rfl,rfl⟩
          exact custody_host_preserves room previous (goodIf id) run
    · exact Or.inl zero
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | ⟨b,member,pre,equation,goodIf⟩
      · exact False.elim (nonzero rfl)
      · refine Or.inr ⟨b,member,pre ++ [.call dst name args], ?_, ?_⟩
        · simpa only [List.append_assoc, List.singleton_append] using equation
        · intro id
          have present : Stmt.call dst name args ∈ b.stmts.toList := by
            rw [equation]; simp
          have allowed := MachinePdaSecondPrefixFrame.allowed_at member id
            (.call dst name args) present
          simp [MachinePdaSecondPrefixFrame.allowed,
            MachinePdaSecondPrefixFrame.safe] at allowed
    · exact Or.inl zero
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    have current : Reach program entryCert helperCerts x f fc d saved
        (.block tgt) (LowerProofs.bindBlockParams tb.params args post) env' :=
      Reach.jump previous found run jump target arity
    exact reached_blocks room current

/-- Every reached second Squads PDA call sees the namespace descriptor pointer
and length written before the first PDA call. The proof follows the only
checked route through the first host result, read-only helper blocks and six
disjoint descriptor updates. -/
theorem second_pda_namespace_words {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    Good x ir := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  rcases reached_route room reach with nonzero | ⟨b,member,pre,equation,goodIf⟩
  · exact False.elim (nonzero zero)
  · have present : Stmt.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] ∈ b.stmts.toList := by
      rw [equation]
      simp
    have id := MachinePdaRouteCertificate.custody_block b member dst present
    exact goodIf id

end VaultV1.Proofs.MachinePdaRouteExecution
