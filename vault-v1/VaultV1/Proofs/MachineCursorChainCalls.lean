import VaultV1.Proofs.MachineCursorChainCount

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorChainCalls
open ArtifactMachine

def index : VReg → Nat
  | 5 => 0
  | 34 | 171 => 1
  | 35 | 172 => 2
  | 173 => 3
  | 174 => 4
  | 175 => 5
  | 176 => 6
  | 177 => 7
  | _ => 0

def chainSources : List VReg := [5,34,35,171,172,173,174,175,176,177]

def chainSource : Stmt → Bool
  | .call _ "fn_0_" args =>
    match args.toList with
    | [source] => chainSources.contains source
    | _ => false
  | _ => false

theorem checked_chain_source_blocks : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (fun s =>
      !chainSource s || b.id == 19 || b.id == 102)) = true := by
  decide +kernel

/-- Every consecutive cursor call in the optimized entry transfers its
previous result to the next argument and increments the canonical slot index. -/
def pairGood (first second : Stmt) : Bool :=
  match second with
  | .call _ "fn_0_" nextArgs =>
    match first, nextArgs.toList with
    | .call (some result) "fn_0_" priorArgs, [nextSource] =>
      match priorArgs.toList with
      | [priorSource] =>
        chainSources.contains priorSource && result == nextSource &&
          chainSources.contains nextSource &&
          index nextSource == index priorSource + 1
      | _ => false
    | _, _ => false
  | _ => true

def checkPairs : List Stmt → Bool
  | [] | [_] => true
  | first :: second :: rest => pairGood first second && checkPairs (second :: rest)

theorem checked_pairs : program.entry.blocks.toList.all
    (fun b => checkPairs b.stmts.toList) = true := by decide +kernel


private theorem pair_in_prefix {pre : List Stmt} {first second : Stmt}
    {rest : List Stmt} (checked : checkPairs (pre ++ first :: second :: rest) = true) :
    pairGood first second = true := by
  induction pre with
  | nil =>
    simp only [List.nil_append, checkPairs, Bool.and_eq_true] at checked
    exact checked.1
  | cons p tail ih =>
    cases tail with
    | nil =>
      simp only [List.cons_append, List.nil_append, checkPairs,
        Bool.and_eq_true] at checked
      exact checked.2.1
    | cons h t =>
      simp only [List.cons_append, checkPairs, Bool.and_eq_true] at checked
      exact ih checked.2

theorem reached_pair {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {first second : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (first :: second :: rest)) ir env) :
    pairGood first second = true := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry, _, _, _, _⟩ |
      ⟨_, _, helperDepth, _, _, _⟩
    · exact entry
    · omega
  subst f
  obtain ⟨b,member,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have checked := List.all_eq_true.mp checked_pairs b member
  rw [equation] at checked
  exact pair_in_prefix checked

/-- A cursor call that begins a reached block is the traversal call or the
first call of one of the fixed-count chains. -/
def firstGood (b : Block) : Bool :=
  match b.stmts.toList with
  | .call _ "fn_0_" args :: _ =>
    (b.id == 4 && args == #[6]) ||
      ((b.id == 19 || b.id == 102) && args == #[5]) ||
      (b.id == 22 && args == #[38]) ||
      (b.id == 105 && args == #[180])
  | _ => true

theorem checked_first : program.entry.blocks.toList.all firstGood = true := by
  decide +kernel

private theorem chain_first {b : Block} {dst : Option VReg}
    {source : VReg} {rest : List Stmt}
    (member : b ∈ program.entry.blocks.toList)
    (equation : b.stmts.toList = Stmt.call dst "fn_0_" #[source] :: rest)
    (chain : source ∈ chainSources) :
    source = 5 ∧ (b.id = 19 ∨ b.id = 102) := by
  have ne6 : source ≠ 6 := by
    intro eq
    subst source
    simp [chainSources] at chain
  have ne38 : source ≠ 38 := by
    intro eq
    subst source
    simp [chainSources] at chain
  have ne180 : source ≠ 180 := by
    intro eq
    subst source
    simp [chainSources] at chain
  have first := List.all_eq_true.mp checked_first b member
  simp only [firstGood, equation, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at first
  rcases first with first | last
  · rcases first with first | third
    · rcases first with ⟨_,bad⟩ | ⟨blocks,eq⟩
      · have value : source = 6 := by
          simpa using congrArg (fun a : Array VReg => a.toList) bad
        exact False.elim (ne6 value)
      · have value : source = 5 := by
          simpa using congrArg (fun a : Array VReg => a.toList) eq
        exact ⟨value,blocks⟩
    · obtain ⟨_,bad⟩ := third
      have value : source = 38 := by
        simpa using congrArg (fun a : Array VReg => a.toList) bad
      exact False.elim (ne38 value)
  · obtain ⟨_,bad⟩ := last
    have value : source = 180 := by
      simpa using congrArg (fun a : Array VReg => a.toList) bad
    exact False.elim (ne180 value)

private theorem body_chain {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {bid : BlockId} {ir : IRState} {env : SvmMeta} {b : Block}
    {dst : Option VReg} {source : VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (found : findBlock? f.blocks.toList bid = some b)
    (equation : b.stmts.toList = Stmt.call dst "fn_0_" #[source] :: rest)
    (chain : source ∈ chainSources) :
    ir.mem = x.initMem ∧ ir.vregs source = accPtr x.ptr specs (index source) := by
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry, _, _, _, _⟩ |
      ⟨_, _, helperDepth, _, _, _⟩
    · exact entry
    · omega
  subst f
  have bidEq : b.id = bid := by
    have filtered : (b.id == bid) = true :=
      List.find?_some (p := fun block : Block => block.id == bid) found
    simpa using filtered
  obtain ⟨rfl, h19 | h102⟩ :=
    chain_first (List.mem_of_find?_eq_some found) equation chain
  · have notZero : bid ≠ 0 := by rw [← bidEq, h19]; decide
    have pointer := MachineFirstAccount.reached_first reach notZero specs
    have memory : ir.mem = x.initMem := by
      rcases MachineParserMemory.reached reach with impossible | result
      · exact False.elim (impossible rfl)
      · apply result
        rw [← bidEq, h19]
        decide
    exact ⟨memory, by simpa [index] using pointer⟩
  · have notZero : bid ≠ 0 := by rw [← bidEq, h102]; decide
    have pointer := MachineFirstAccount.reached_first reach notZero specs
    have memory : ir.mem = x.initMem := by
      rcases MachineParserMemory.reached reach with impossible | result
      · exact False.elim (impossible rfl)
      · apply result
        rw [← bidEq, h102]
        decide
    exact ⟨memory, by simpa [index] using pointer⟩

/-- At any cursor call in a fixed-count chain, the static source index is
within the chain's guarded account count. -/
def sourceBound (b : Block) : Bool := b.stmts.toList.all fun s =>
  match s with
  | .call _ "fn_0_" args =>
    match args.toList with
    | [source] =>
      if b.id == 19 then decide (index source < 3)
      else if b.id == 102 then decide (index source < 8)
      else true
    | _ => false
  | _ => true

theorem checked_source_bound : program.entry.blocks.toList.all sourceBound = true := by
  decide +kernel

theorem pair_to_chain {dst nextDst : Option VReg}
    {name : String} {args : Array VReg} {source : VReg}
    (pair : pairGood (Stmt.call dst name args)
      (Stmt.call nextDst "fn_0_" #[source]) = true) :
    ∃ prior : VReg, name = "fn_0_" ∧ dst = some source ∧
      args = #[prior] ∧ prior ∈ chainSources ∧ source ∈ chainSources ∧
      index source = index prior + 1 := by
  cases dst with
  | none => simp [pairGood] at pair
  | some d =>
    by_cases label : name = "fn_0_"
    · subst name
      cases list : args.toList with
      | nil => simp [pairGood, list] at pair
      | cons prior tail =>
        cases tail with
        | nil =>
          simp only [pairGood, list, Bool.and_eq_true, beq_iff_eq] at pair
          obtain ⟨⟨⟨priorChain, resultEq⟩, sourceChain⟩, nextIndex⟩ := pair
          refine ⟨prior, rfl, ?_, ?_,
            List.contains_iff_mem.mp priorChain,
            List.contains_iff_mem.mp sourceChain, nextIndex⟩
          · simpa using congrArg some resultEq
          · exact Array.toList_inj.mp (by simpa using list)
        | cons h t => simp [pairGood, list] at pair
    · simp [pairGood, label] at pair

/-- Every reached fixed-chain cursor source is an original serialized slot.
The guarded account count and the optimized call inventory are both used. -/
theorem reached_source_inside {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {source : VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_0_" #[source] :: rest)) ir env)
    (chain : source ∈ chainSources) : index source < specs.length := by
  obtain ⟨b,member,pre,equation,three,eight⟩ :=
    MachineCursorChainCount.reached_cursor_origin layout reach
  have site : Stmt.call dst "fn_0_" #[source] ∈ b.stmts.toList := by
    rw [equation]
    simp
  have sourceTrue : chainSource (Stmt.call dst "fn_0_" #[source]) = true := by
    simpa [chainSource] using (List.contains_iff_mem.mpr chain)
  have blockCheck := List.all_eq_true.mp
    (List.all_eq_true.mp checked_chain_source_blocks b member)
    (Stmt.call dst "fn_0_" #[source]) site
  rw [sourceTrue] at blockCheck
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at blockCheck
  have boundCheck := List.all_eq_true.mp
    (List.all_eq_true.mp checked_source_bound b member)
    (Stmt.call dst "fn_0_" #[source]) site
  rcases blockCheck with h19 | h102
  · have indexBound : index source < 3 := by
      simpa [h19] using boundCheck
    have count := three h19
    omega
  · have indexBound : index source < 8 := by
      simpa [h102] using boundCheck
    have count := eight h102
    omega

private theorem resume_chain {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {name : String} {args : Array VReg} {rest : List Stmt}
    {nextDst : Option VReg} {source : VReg} {hf : Func}
    {fuel : Nat} {rv : UInt64} {mem' : UInt64 → UInt8} {env' : SvmMeta}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (previous : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: .call nextDst "fn_0_" #[source] :: rest)) ir env)
    (found : findHelper? program.helpers.toList name = some hf)
    (run : evalIRProgBlocks program solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted rv mem' env')
    (pair : pairGood (.call dst name args) (.call nextDst "fn_0_" #[source]) = true)
    (priorFact : ∀ prior, name = "fn_0_" → args = #[prior] →
      prior ∈ chainSources →
      ir.mem = x.initMem ∧ ir.vregs prior = accPtr x.ptr specs (index prior)) :
    (retState ir dst rv mem').mem = x.initMem ∧
      (retState ir dst rv mem').vregs source = accPtr x.ptr specs (index source) := by
  obtain ⟨prior,nameEq,dstEq,argsEq,priorChain,sourceChain,indexEq⟩ :=
    pair_to_chain pair
  have old := priorFact prior nameEq argsEq priorChain
  have inside := reached_source_inside layout (by simpa [nameEq,argsEq] using previous)
    priorChain
  subst name
  subst dst
  subst args
  rw [MachineCursorHelper.actual_helper] at found
  cases found
  have result := MachineCursorHelper.returns fuel
    (initFuncIRState MachineCursorHelper.cursorFunction ([prior].map ir.vregs)
      ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes)
    env rv mem' env' run
  have pointer : (initFuncIRState MachineCursorHelper.cursorFunction
      ([prior].map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes).vregs 0 = accPtr x.ptr specs (index prior) := by
    simpa [initFuncIRState, MachineCursorHelper.cursorFunction,
      bindParallelVals, IRState.setVReg] using old.2
  have currentLayout : ValidSerializedInput ({mem := ir.mem} : SvmState)
      x.ptr specs ixLen := by rw [old.1]; exact layout
  have next := SourceLayout.next_cursor currentLayout inside
  rw [pointer] at result
  change SourceHelpers.nextCursorValue ir.mem
    (accPtr x.ptr specs (index prior)) = accPtr x.ptr specs (index prior + 1) at next
  obtain ⟨rvEq,memEq,_⟩ := result
  have initialMem : (initFuncIRState MachineCursorHelper.cursorFunction
      ([prior].map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes).mem = ir.mem := by
    simp [initFuncIRState]
  rw [initialMem] at rvEq memEq
  rw [next] at rvEq
  constructor
  · simp [retState, memEq, old.1]
  · simp [retState, rvEq, indexEq]

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∀ dst source rest,
      ss = Stmt.call dst "fn_0_" #[source] :: rest →
      source ∈ chainSources →
      ir.mem = x.initMem ∧
        ir.vregs source = accPtr x.ptr specs (index source)

/-- Every reached intermediate fixed-chain call receives the exact serialized
slot pointer produced by its predecessor. This is proved over the production
Reach relation, including the actual outlined helper result. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x specs depth loc ir := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro dst source rest equation chain
      exact body_chain previous found equation chain
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro dst source tail equation chain
      cases equation
      have pair := reached_pair previous
      cases s <;> simp [pairGood, evalIRStmt] at pair run
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro nextDst source tail equation chain
      cases equation
      have pair := reached_pair previous
      simp [pairGood] at pair
    · exact Or.inl zero
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro nextDst source tail equation chain
      cases equation
      have pair := reached_pair previous
      rcases ih with impossible | priorFacts
      · exact False.elim (impossible rfl)
      · have priorFact : ∀ prior, name = "fn_0_" → args = #[prior] →
            prior ∈ chainSources → ir.mem = x.initMem ∧
              ir.vregs prior = accPtr x.ptr specs (index prior) := by
          intro prior nameEq argsEq priorChain
          subst name
          subst args
          exact priorFacts _ _ _ rfl priorChain
        exact resume_chain layout previous found run pair priorFact
    · exact Or.inl zero
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · exact Or.inr trivial
    · exact Or.inl zero

end VaultV1.Proofs.MachineCursorChainCalls
