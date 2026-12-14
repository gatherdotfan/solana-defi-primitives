import VaultV1.Proofs.MachineZeroWordsStep

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineZeroWordsBaseReach
open ArtifactMachine

private def stable (b : Block) : Bool :=
  !b.params.contains 0 && b.stmts.toList.all (fun s => s.defReg? != some 0)

private theorem checked : MachineZeroWordsShape.zeroFunction.blocks.toList.all stable = true := by
  decide +kernel

private theorem absent (b : Block)
    (member : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList) :
    0 ∉ b.params.toList ∧ ∀ s ∈ b.stmts.toList, s.defReg? ≠ some 0 := by
  have check := List.all_eq_true.mp checked b member
  obtain ⟨param,stmts⟩ := Bool.and_eq_true_iff.mp check
  constructor
  · intro mem
    have yes := List.contains_iff_mem.mpr mem
    simp only [Array.contains_toList] at yes
    rw [yes] at param
    cases param
  · intro s smem
    simpa only [bne_iff_ne] using List.all_eq_true.mp stmts s smem

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 0) :
    (retState ir dst value mem).vregs 0 = ir.vregs 0 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 0 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 0 _ ne, IRState.setMem_vregs]

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (f : Func) (depth : Nat) (ir : IRState) : Prop :=
  depth ≠ 1 ∨ f ≠ MachineZeroWordsShape.zeroFunction ∨
    ir.vregs 0 = accPtr x.ptr specs 0 + UInt64.ofNat 88

/-- The original canonical first-account data pointer persists in register 0
through every reached optimized zeroing-helper state. -/
theorem reached {x : LowerObservation.Input} {specs f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x specs f depth ir := by
  induction reach with
  | entry => exact Or.inl (by omega)
  | body _ _ ih => exact ih
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | other | value
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl other)
    · by_cases dOne : d = 1
      · subst d
        by_cases fZero : f = MachineZeroWordsShape.zeroFunction
        · subst f
          obtain ⟨b,member,pre,equation⟩ := MachineSyscallInventory.reached_origin previous
          have smem : s ∈ b.stmts.toList := by rw [equation]; simp
          have noDef := (absent b member).2 s smem
          have same := evalIRStmt_vreg_of_defReg_ne _ _ _ _ noDef run
          exact Or.inr (Or.inr (same.trans value))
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
        have pointer := MachineZeroWordsConstants.reached_pointer (specs := specs) previous
        have argsEq := (MachineZeroWordsShape.reached_call previous).1
        subst args
        have value : (initFuncIRState MachineZeroWordsShape.zeroFunction
            ([600,317,601].map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes).vregs 0 =
            accPtr x.ptr specs 0 + UInt64.ofNat 88 := by
          simpa [initFuncIRState, MachineZeroWordsShape.zeroFunction,
            bindParallelVals, IRState.setVReg] using pointer
        exact Or.inr (Or.inr value)
      · exact Or.inr (Or.inl zero)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
      ⟨_,_,_,_,_,leaf⟩
    · exact Or.inl (by omega)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with nonzero | other | value
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl other)
    · by_cases dOne : d = 1
      · subst d
        by_cases fZero : f = MachineZeroWordsShape.zeroFunction
        · subst f
          have bmem : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList :=
            List.mem_of_find?_eq_some found
          have tbmem : tb ∈ MachineZeroWordsShape.zeroFunction.blocks.toList :=
            List.mem_of_find?_eq_some target
          have post0 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 0 (absent b bmem).2 run
          have bind0 := MachineRegisterFacts.parameters_preserve post tb.params args 0
            (absent tb tbmem).1
          exact Or.inr (Or.inr (bind0.trans (post0.trans value)))
        · exact Or.inr (Or.inl fZero)
      · exact Or.inl dOne

end VaultV1.Proofs.MachineZeroWordsBaseReach
