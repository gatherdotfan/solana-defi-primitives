import VaultV1.Proofs.MachineZeroWordsBaseReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineZeroWordsLoopReach
open ArtifactMachine
private def full : List Stmt := [.binOp .add64 8 0 4] ++ MachineZeroWordsStep.storeTail
private def Payload : Location → IRState → Prop
  | .block bid, ir =>
    if bid = 0 then ir.vregs 1 = 0 ∧ ir.vregs 2 = 18
    else if bid = 1 then MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5)
    else if bid = 2 then MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) ∧ ir.vregs 5 ≠ 0
    else True
  | .stmts ss, ir =>
    (ss = full → MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) ∧ ir.vregs 5 ≠ 0) ∧
    (ss = MachineZeroWordsStep.storeTail →
      MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) ∧
      ir.vregs 5 ≠ 0 ∧ ir.vregs 8 = ir.vregs 0 + ir.vregs 4)

def Holds (f : Func) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 1 ∨ f ≠ MachineZeroWordsShape.zeroFunction ∨ Payload loc ir

private theorem max_block_length (b : Block)
    (member : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList) :
    b.stmts.toList.length ≤ 4 := by
  simp [MachineZeroWordsShape.zeroFunction] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

private theorem no_full_predecessor (b : Block)
    (member : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList)
    (pre : List Stmt) (s : Stmt)
    (eq : b.stmts.toList = pre ++ s :: full) : False := by
  have length := max_block_length b member
  have eqLen := congrArg List.length eq
  simp [full,MachineZeroWordsStep.storeTail] at eqLen
  have lb : b.stmts.size ≤ 4 := by simpa using length
  omega

theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds f depth loc ir := by
  induction reach with
  | entry => exact Or.inl (by omega)
  | @body f fc d saved bid ir env b previous found ih =>
    rcases ih with nonzero | other | held
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl other)
    · by_cases dOne : d = 1
      · subst d
        by_cases fZero : f = MachineZeroWordsShape.zeroFunction
        · subst f
          have bmem : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList :=
            List.mem_of_find?_eq_some found
          have bidEq : b.id = bid := by
            have yes := List.find?_some (p := fun b : Block => b.id == bid) found
            simpa using yes
          simp [MachineZeroWordsShape.zeroFunction] at bmem
          rcases bmem with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (by simp [Payload,full,MachineZeroWordsStep.storeTail]))
          · exact Or.inr (Or.inr (by simp [Payload,full,MachineZeroWordsStep.storeTail]))
          · have bid2 : bid = 2 := by simpa using bidEq.symm
            subst bid
            have state : MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) ∧ ir.vregs 5 ≠ 0 := by
              simpa [Payload] using held
            exact Or.inr (Or.inr (by simpa [Payload,full,MachineZeroWordsStep.storeTail] using state))
          · exact Or.inr (Or.inr (by simp [Payload,full,MachineZeroWordsStep.storeTail]))
        · exact Or.inr (Or.inl fZero)
      · exact Or.inl dOne
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | other | held
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl other)
    · by_cases dOne : d = 1
      · subst d
        by_cases fZero : f = MachineZeroWordsShape.zeroFunction
        · subst f
          obtain ⟨b,bmem,pre,equation⟩ := MachineSyscallInventory.reached_origin previous
          refine Or.inr (Or.inr ?_)
          constructor
          · intro restFull
            exact False.elim (no_full_predecessor b bmem pre s (by rw [restFull] at equation; exact equation))
          · intro restTail
            have shape := MachineZeroWordsStep.store_predecessor b bmem pre s
              (by rw [restTail] at equation; exact equation)
            have first := shape.1
            subst s
            have prevFull : Stmt.binOp .add64 8 0 4 :: rest = full := by
              rw [restTail]
              rfl
            obtain ⟨state,nonzero⟩ := held.1 prevFull
            have setup := MachineZeroWordsStep.first_store_setup run
            have statePost : MachineZeroWordsLoopBound.State (post.vregs 4) (post.vregs 5) := by
              rw [setup.2.1, setup.2.2.1]
              exact state
            have nonzeroPost : post.vregs 5 ≠ 0 := by rw [setup.2.2.1]; exact nonzero
            have addrPost : post.vregs 8 = post.vregs 0 + post.vregs 4 := by
              rw [setup.2.2.2, setup.1, setup.2.1]
            exact ⟨statePost,nonzeroPost,addrPost⟩
        · exact Or.inr (Or.inl fZero)
      · exact Or.inl dOne
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
      ⟨_,_,_,_,_,leaf⟩
    · exact Or.inl (by omega)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
      ⟨_,_,_,_,_,leaf⟩
    · subst d
      by_cases zero : hf = MachineZeroWordsShape.zeroFunction
      · subst hf
        have label : name = "fn_5_" := by
          have h := List.find?_some (p := fun h : Func => h.labelPrefix == name) found
          have eq : MachineZeroWordsShape.zeroFunction.labelPrefix = name := eq_of_beq h
          simpa [MachineZeroWordsShape.zeroFunction] using eq.symm
        subst name
        have started := MachineZeroWordsConstants.helper_entry layout headroom previous
        exact Or.inr (Or.inr (by simpa [Payload] using started.2))
      · exact Or.inr (Or.inl zero)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
      ⟨_,_,_,_,_,leaf⟩
    · exact Or.inl (by omega)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with nonzero | other | held
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl other)
    · by_cases dOne : d = 1
      · subst d
        by_cases fZero : f = MachineZeroWordsShape.zeroFunction
        · subst f
          have bmem : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList :=
            List.mem_of_find?_eq_some found
          have bidEq : b.id = bid := by
            have yes := List.find?_some (p := fun b : Block => b.id == bid) found
            simpa using yes
          simp [MachineZeroWordsShape.zeroFunction] at bmem
          rcases bmem with rfl | rfl | rfl | rfl
          · have bid0 : bid = 0 := by simpa using bidEq.symm
            subst bid
            have initial : ir.vregs 1 = 0 ∧ ir.vregs 2 = 18 := by
              simpa [Payload] using held
            have run0 : ir = post ∧ env = env' := by
              simpa [MachineZeroWordsShape.zeroFunction, evalIRProgStmts_nil] using run
            obtain ⟨rfl,rfl⟩ := run0
            have jump0 : 1 = tgt ∧ #[1,2] = args := by
              simpa [MachineZeroWordsShape.zeroFunction, evalIRTerm] using jump
            obtain ⟨rfl,rfl⟩ := jump0
            simp [MachineZeroWordsShape.zeroFunction, findBlock?] at target
            cases target
            exact Or.inr (Or.inr (by
              simpa [Payload,bindBlockParams,bindParallelVals,IRState.setVReg,
                MachineZeroWordsLoopBound.State, initial.1, initial.2] using
                MachineZeroWordsLoopBound.initial))
          · have bid1 : bid = 1 := by simpa using bidEq.symm
            subst bid
            have state : MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) := by
              simpa [Payload] using held
            have run1 : ir = post ∧ env = env' := by
              simpa [MachineZeroWordsShape.zeroFunction, evalIRProgStmts_nil] using run
            obtain ⟨rfl,rfl⟩ := run1
            by_cases countZero : ir.vregs 5 = 0
            · have jump3 : 3 = tgt ∧ #[] = args := by
                simpa [MachineZeroWordsShape.zeroFunction, evalIRTerm,
                  CmpOp.evalU64, show Proofs.signExt32 0 = 0 by rfl,
                  countZero] using jump
              obtain ⟨rfl,rfl⟩ := jump3
              simp [MachineZeroWordsShape.zeroFunction, findBlock?] at target
              cases target
              exact Or.inr (Or.inr (by simp [Payload]))
            · have jump2 : 2 = tgt ∧ #[] = args := by
                simpa [MachineZeroWordsShape.zeroFunction, evalIRTerm,
                  CmpOp.evalU64, show Proofs.signExt32 0 = 0 by rfl,
                  countZero] using jump
              obtain ⟨rfl,rfl⟩ := jump2
              simp [MachineZeroWordsShape.zeroFunction, findBlock?] at target
              cases target
              exact Or.inr (Or.inr (by simpa [Payload,bindBlockParams,
                bindParallelVals] using And.intro state countZero))
          · have bid2 : bid = 2 := by simpa using bidEq.symm
            subst bid
            have old : MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5) ∧ ir.vregs 5 ≠ 0 := by
              simpa [Payload] using held
            have effects := MachineZeroWordsStep.store_block_values
              (by simpa [MachineZeroWordsShape.zeroFunction] using run)
            have jump1 : 1 = tgt ∧ #[10,12] = args := by
              simpa [MachineZeroWordsShape.zeroFunction, evalIRTerm] using jump
            obtain ⟨rfl,rfl⟩ := jump1
            simp [MachineZeroWordsShape.zeroFunction, findBlock?] at target
            cases target
            have advance := MachineZeroWordsLoopBound.next old.1 old.2
            have nextState : MachineZeroWordsLoopBound.State (post.vregs 10) (post.vregs 12) := by
              rw [effects.2.1, effects.2.2.1]
              exact advance
            exact Or.inr (Or.inr (by simpa [Payload,bindBlockParams,
              bindParallelVals,IRState.setVReg] using nextState))
          · simp [evalIRTerm] at jump
        · exact Or.inr (Or.inl fZero)
      · exact Or.inl dOne

/-- The actual reached store instruction in the optimized zeroing helper
cannot touch compiler spills for an authentic bounded serialized input. -/
theorem reached_store {x : LowerObservation.Input} {specs ixLen fc saved ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x MachineZeroWordsShape.zeroFunction
      fc 1 saved (.stmts MachineZeroWordsStep.storeTail) ir env) :
    stmtMemDisjointFromSpills x.privateRegion ir (.storeImm .b8 8 0 0) := by
  have loop := reached layout headroom reach
  rcases loop with impossible | other | valid
  · exact False.elim (impossible rfl)
  · exact False.elim (other rfl)
  have atStore := valid.2 rfl
  have original := MachineZeroWordsBaseReach.reached (specs := specs) reach
  rcases original with impossible | other | base
  · exact False.elim (impossible rfl)
  · exact False.elim (other rfl)
  exact MachineZeroWordsStep.store_safe layout headroom privateEq room below ir
    base atStore.1 atStore.2.1 atStore.2.2

/-- Every reached ordinary memory instruction in zeroWords is its unique
store, which is spill-safe under authentic serialized account geometry. -/
theorem reached_ordinary {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env}
    {s : Stmt} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env)
    (name : f.name = "LeanSVM.CPI.zeroWords")
    (ordinary : MachineHelperBounds.ordinaryAccess s = true) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  have fmem : f ∈ program.helpers.toList := by
    rcases MachineReach.shape reach with ⟨entry,_,_,_,_⟩ |
      ⟨member,_,_,_,_,_⟩
    · subst f
      have different : program.entry.name ≠ "LeanSVM.CPI.zeroWords" := by decide +kernel
      exact False.elim (different name)
    · exact member
  have func := MachineZeroWordsShape.identified f fmem name
  subst f
  have depthOne : depth = 1 := by
    rcases MachineReach.shape reach with ⟨entry,_,depthZero,_,_⟩ |
      ⟨_,_,helperDepth,_,_,_⟩
    · have different : program.entry.name ≠ MachineZeroWordsShape.zeroFunction.name :=
        by decide +kernel
      exact False.elim (different (congrArg Func.name entry).symm)
    · exact helperDepth
  subst depth
  obtain ⟨b,bmem,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have site := MachineZeroWordsStep.ordinary_site b bmem pre s rest equation ordinary
  have statement : s = .storeImm .b8 8 0 0 := by
    have h := congrArg List.head? site
    simpa [MachineZeroWordsStep.storeTail] using h
  subst s
  have exactReach : Reach program entryCert helperCerts x
      MachineZeroWordsShape.zeroFunction fc 1 saved
      (.stmts MachineZeroWordsStep.storeTail) ir env := by
    simpa only [site] using reach
  exact reached_store layout headroom privateEq room below exactReach

theorem reached_access {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env}
    {s : Stmt} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env)
    (name : f.name = "LeanSVM.CPI.zeroWords") :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  by_cases ordinary : MachineHelperBounds.ordinaryAccess s = true
  · exact reached_ordinary layout headroom privateEq room below reach name ordinary
  · have fmem : f ∈ program.helpers.toList := by
      rcases MachineReach.shape reach with ⟨entry,_,_,_,_⟩ |
        ⟨member,_,_,_,_,_⟩
      · subst f
        have different : program.entry.name ≠ "LeanSVM.CPI.zeroWords" := by decide +kernel
        exact False.elim (different name)
      · exact member
    have func := MachineZeroWordsShape.identified f fmem name
    subst f
    obtain ⟨b,bmem,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
    have smem : s ∈ b.stmts.toList := by rw [equation]; simp
    simp [MachineZeroWordsShape.zeroFunction] at bmem
    rcases bmem with rfl | rfl | rfl | rfl
    · simp at smem
    · simp at smem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at smem
      rcases smem with rfl | rfl | rfl | rfl
      · trivial
      · simp [MachineHelperBounds.ordinaryAccess] at ordinary
      · trivial
      · trivial
    · simp at smem
      subst s
      trivial

end VaultV1.Proofs.MachineZeroWordsLoopReach
