import VaultV1.Proofs.MachineFirstAccountSuffix
import VaultV1.Proofs.MachineHelperBounds

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineWriteInfoHelper
open ArtifactMachine

def writeName : String := "LeanSVM.CPI.writeAccountInfo"

def stable (f : Func) : Bool :=
  if f.name == writeName then
    f.labelPrefix == "fn_3_" && f.params == #[0,1] &&
    f.blocks.toList.all (fun b =>
      !b.params.contains 0 && !b.params.contains 1 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0 && s.defReg? != some 1))
  else true

theorem checked : program.helpers.toList.all stable = true := by decide +kernel

private theorem fields (f : Func) (member : f ∈ program.helpers.toList)
    (name : f.name = writeName) :
    f.labelPrefix = "fn_3_" ∧ f.params = #[0,1] ∧
    f.blocks.toList.all (fun b =>
      !b.params.contains 0 && !b.params.contains 1 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0 && s.defReg? != some 1)) = true := by
  have h := List.all_eq_true.mp checked f member
  simp only [stable, name, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq] at h
  simpa only [and_assoc] using h

def Holds (x : LowerObservation.Input) (f : Func) (depth : Nat) (ir : IRState) : Prop :=
  depth ≠ 1 ∨ f.name ≠ writeName ∨
    (ir.vregs 0 = x.initStackSp - 112 ∧ ir.vregs 1 = accPtr x.ptr [] 0)

private theorem absent {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved (.stmts (s :: rest)) ir env)
    (name : f.name = writeName) :
    s.defReg? ≠ some 0 ∧ s.defReg? ≠ some 1 := by
  have fmem : f ∈ program.helpers.toList := by
    rcases MachineReach.shape reach with ⟨_, _, dZero, _, _⟩ | ⟨member, _, _, _, _, _⟩
    · omega
    · exact member
  obtain ⟨b, bmem, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  have smem : s ∈ b.stmts.toList := by rw [equation]; simp
  have block := List.all_eq_true.mp (fields f fmem name).2.2 b bmem
  have noDefs := (Bool.and_eq_true_iff.mp block).2
  have statement := List.all_eq_true.mp noDefs s smem
  simpa only [Bool.and_eq_true, bne_iff_ne] using statement

private theorem block_absent (f : Func) (fmem : f ∈ program.helpers.toList)
    (name : f.name = writeName) (b : Block) (bmem : b ∈ f.blocks.toList) :
    0 ∉ b.params.toList ∧ 1 ∉ b.params.toList ∧
    (∀ s ∈ b.stmts.toList, s.defReg? ≠ some 0 ∧ s.defReg? ≠ some 1) := by
  have block := List.all_eq_true.mp (fields f fmem name).2.2 b bmem
  obtain ⟨both, stmts⟩ := Bool.and_eq_true_iff.mp block
  obtain ⟨p0,p1⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨?_, ?_, ?_⟩
  · intro member
    have yes := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at yes
    rw [yes] at p0
    cases p0
  · intro member
    have yes := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at yes
    rw [yes] at p1
    cases p1
  · intro s member
    have statement := List.all_eq_true.mp stmts s member
    simpa only [Bool.and_eq_true, bne_iff_ne] using statement

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8)
    (d0 : dst ≠ some 0) (d1 : dst ≠ some 1) :
    (retState ir dst value mem).vregs 0 = ir.vregs 0 ∧
    (retState ir dst value mem).vregs 1 = ir.vregs 1 := by
  cases dst with
  | none => exact ⟨rfl, rfl⟩
  | some d =>
    have ne0 : 0 ≠ d := by intro eq; exact d0 (by simp [eq])
    have ne1 : 1 ≠ d := by intro eq; exact d1 (by simp [eq])
    constructor
    · simp only [retState, IRState.setVReg_ne _ d 0 _ ne0, IRState.setMem_vregs]
    · simp only [retState, IRState.setVReg_ne _ d 1 _ ne1, IRState.setMem_vregs]

private theorem initial_values (f : Func) (params : f.params = #[0,1])
    (args : Array VReg) (argsEq : args = #[570,5])
    (ir : IRState) (sp : UInt64) :
    (initFuncIRState f (args.toList.map ir.vregs) ir.mem sp
      ir.rodataBase ir.rodataBytes).vregs 0 = ir.vregs 570 ∧
    (initFuncIRState f (args.toList.map ir.vregs) ir.mem sp
      ir.rodataBase ir.rodataBytes).vregs 1 = ir.vregs 5 := by
  subst args
  simp [initFuncIRState, params, bindParallelVals, IRState.setVReg]

private theorem callee_values {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {name : String} {args : Array VReg} {rest : List Stmt}
    {hf : Func} (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: rest)) ir env)
    (found : findHelper? program.helpers.toList name = some hf)
    (helperName : hf.name = writeName) :
    (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes).vregs 0 = x.initStackSp - 112 ∧
    (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes).vregs 1 = accPtr x.ptr [] 0 := by
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have hfFields := fields hf member helperName
  have label : hf.labelPrefix = name := eq_of_beq
    (List.find?_some (p := fun h : Func => h.labelPrefix == name) found)
  have nameEq : name = "fn_3_" := by rw [← label]; exact hfFields.1
  rw [nameEq] at reach
  obtain ⟨argsEq, value⟩ := MachineHelperCallRegister.reached_write_info reach
  have source := MachineFirstAccountSuffix.reached_write_info_source reach
  have initial := initial_values hf hfFields.2.1 args argsEq ir (ir.stackPtr + 4096)
  have callerValue : ir.vregs 570 = x.initStackSp - 112 := by
    rw [value, show LeanSVM.Compiler.Proofs.signExt16 (-112) = -(112 : UInt64) by decide,
      UInt64.add_neg_eq_sub]
  exact ⟨initial.1.trans callerValue, initial.2.trans source⟩

/-- Every reached writeAccountInfo helper state retains its two authentic
caller arguments through all internal statements and block transitions. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x f depth ir := by
  induction reach with
  | entry => exact Or.inl (by omega)
  | body _ _ ih => exact ih
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with dNe | nNe | ⟨v0,v1⟩
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = writeName
        · have ab := absent previous fName
          refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · exact (evalIRStmt_vreg_of_defReg_ne _ _ _ _ ab.1 run).trans v0
          · exact (evalIRStmt_vreg_of_defReg_ne _ _ _ _ ab.2 run).trans v1
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne

  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with dNe | nNe | ⟨v0,v1⟩
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = writeName
        · have ab := absent previous fName
          have kept := returned ir dst rv mem' ab.1 ab.2
          exact Or.inr (Or.inr ⟨kept.1.trans v0, kept.2.trans v1⟩)
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    rcases MachineReach.shape previous with ⟨_, _, dZero, _, _⟩ | ⟨_, _, _, _, _, leaf⟩
    · subst d
      by_cases helperName : hf.name = writeName
      · exact Or.inr (Or.inr (callee_values previous found helperName))
      · exact Or.inr (Or.inl helperName)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with dNe | nNe | ⟨v0,v1⟩
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = writeName
        · have ab := absent previous fName
          have kept := returned ir dst rv mem' ab.1 ab.2
          exact Or.inr (Or.inr ⟨kept.1.trans v0, kept.2.trans v1⟩)
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with dNe | nNe | ⟨v0,v1⟩
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = writeName
        · have fmem : f ∈ program.helpers.toList := by
            rcases MachineReach.shape previous with ⟨_, _, dZero, _, _⟩ | ⟨member, _, _, _, _, _⟩
            · omega
            · exact member
          have source := block_absent f fmem fName b (List.mem_of_find?_eq_some found)
          have destination := block_absent f fmem fName tb (List.mem_of_find?_eq_some target)
          have post0 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 0 (fun s hs => (source.2.2 s hs).1) run
          have post1 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 1 (fun s hs => (source.2.2 s hs).2) run
          have bind0 := MachineRegisterFacts.parameters_preserve post tb.params args 0 destination.1
          have bind1 := MachineRegisterFacts.parameters_preserve post tb.params args 1 destination.2.1
          exact Or.inr (Or.inr ⟨bind0.trans (post0.trans v0), bind1.trans (post1.trans v1)⟩)
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne


private theorem output_region (sp : UInt64) :
    MachineHelperBounds.Region sp (sp - 112) 56 := by
  right
  refine ⟨336, ?_, by decide⟩
  have constant : -(448 : UInt64) + UInt64.ofNat 336 = -(112 : UInt64) := by decide
  simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc] using
    (congrArg (fun t : UInt64 => sp + t) constant).symm

private theorem source_region (sp ptr : UInt64)
    (above : ACC_MEM_LO.toNat ≤ ptr.toNat)
    (bound : ptr.toNat + 96 ≤ 2 ^ 64) :
    MachineHelperBounds.Region sp (accPtr ptr [] 0) 88 := by
  left
  rw [SourceLayout.first_account]
  have noWrap : ptr.toNat + 8 < 2 ^ 64 := by omega
  have value : (ptr + 8).toNat = ptr.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (by change ptr.toNat + 8 < 2 ^ 64; exact noWrap)
  rw [value]
  constructor <;> omega

/-- All 13 actual writeAccountInfo helper loads/stores avoid compiler spills.
The two pointer values are derived from Reach and live entry call arguments;
the remaining geometric premises describe the authentic serialized base. -/
theorem reached_access {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved (.stmts (s :: rest)) ir env)
    (name : f.name = writeName)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (above : ACC_MEM_LO.toNat ≤ x.ptr.toNat)
    (bound : x.ptr.toNat + 96 ≤ 2 ^ 64) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  have values : ir.vregs 0 = x.initStackSp - 112 ∧
      ir.vregs 1 = accPtr x.ptr [] 0 := by
    rcases reached reach with dNe | nNe | pair
    · exact False.elim (dNe rfl)
    · exact False.elim (nNe name)
    · exact pair
  have w0 : MachineHelperBounds.width f 0 = 56 := by simp [MachineHelperBounds.width, name, writeName]
  have w1 : MachineHelperBounds.width f 1 = 88 := by simp [MachineHelperBounds.width, name, writeName]
  have g0 := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 0) 56 room below
    (by rw [values.1]; exact output_region x.initStackSp)
  have g1 := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 1) 88 room below
    (by rw [values.2]; exact source_region x.initStackSp x.ptr above bound)
  apply MachineHelperBounds.reached_helper_site reach
  · intro base
    by_cases b0 : base = 0
    · subst base
      rw [w0, privateEq]
      exact g0.2
    · by_cases b1 : base = 1
      · subst base
        rw [w1, privateEq]
        exact g1.2
      · have zero : MachineHelperBounds.width f base = 0 := by
          simp [MachineHelperBounds.width, name, writeName, b0, b1]
        rw [zero]
        intro a inside
        change (ir.vregs base).toNat ≤ a.toNat ∧
          a.toNat < (ir.vregs base).toNat at inside
        omega
  · intro base
    by_cases b0 : base = 0
    · subst base
      rw [w0]
      exact g0.1
    · by_cases b1 : base = 1
      · subst base
        rw [w1]
        exact g1.1
      · have zero : MachineHelperBounds.width f base = 0 := by
          simp [MachineHelperBounds.width, name, writeName, b0, b1]
        rw [zero, Nat.add_zero]
        exact Nat.le_of_lt (ir.vregs base).toNat_lt
end VaultV1.Proofs.MachineWriteInfoHelper
