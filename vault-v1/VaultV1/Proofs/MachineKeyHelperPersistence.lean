import VaultV1.Proofs.MachineLinkedAccessFrontier2

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyHelperPersistence
open ArtifactMachine

def keyHelper (name : String) : Prop :=
  name = "LeanSVM.pubkeyEq" ∨ name = "LeanSVM.pubkeyCopy"

def stable (f : Func) : Bool :=
  if f.name == "LeanSVM.pubkeyEq" || f.name == "LeanSVM.pubkeyCopy" then
    f.params == #[0,1] && f.blocks.toList.all (fun b =>
      !b.params.contains 0 && !b.params.contains 1 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0 && s.defReg? != some 1))
  else true

theorem checked : program.helpers.toList.all stable = true := by decide +kernel

private theorem fields (f : Func) (member : f ∈ program.helpers.toList)
    (name : keyHelper f.name) :
    f.params = #[0,1] ∧ f.blocks.toList.all (fun b =>
      !b.params.contains 0 && !b.params.contains 1 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0 && s.defReg? != some 1)) = true := by
  have check := List.all_eq_true.mp checked f member
  rcases name with eq | copy
  · simp only [stable, eq, beq_self_eq_true, Bool.true_or,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at check
    exact check
  · simp only [stable, copy, beq_self_eq_true, Bool.or_true,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at check
    exact check

private theorem block_absent (f : Func) (member : f ∈ program.helpers.toList)
    (name : keyHelper f.name) (b : Block) (bmem : b ∈ f.blocks.toList) :
    0 ∉ b.params.toList ∧ 1 ∉ b.params.toList ∧
    (∀ s ∈ b.stmts.toList, s.defReg? ≠ some 0 ∧ s.defReg? ≠ some 1) := by
  have block := List.all_eq_true.mp (fields f member name).2 b bmem
  obtain ⟨both,stmts⟩ := Bool.and_eq_true_iff.mp block
  obtain ⟨p0,p1⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨?_,?_,?_⟩
  · intro mem
    have yes := List.contains_iff_mem.mpr mem
    simp only [Array.contains_toList] at yes
    rw [yes] at p0
    cases p0
  · intro mem
    have yes := List.contains_iff_mem.mpr mem
    simp only [Array.contains_toList] at yes
    rw [yes] at p1
    cases p1
  · intro s smem
    have statement := List.all_eq_true.mp stmts s smem
    simpa only [Bool.and_eq_true, bne_iff_ne] using statement

private theorem absent {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved
      (.stmts (s :: rest)) ir env)
    (name : keyHelper f.name) :
    s.defReg? ≠ some 0 ∧ s.defReg? ≠ some 1 := by
  have member : f ∈ program.helpers.toList := by
    rcases MachineReach.shape reach with ⟨_,_,depthZero,_,_⟩ |
      ⟨helper,_,_,_,_,_⟩
    · omega
    · exact helper
  obtain ⟨b,bmem,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have smem : s ∈ b.stmts.toList := by rw [equation]; simp
  exact (block_absent f member name b bmem).2.2 s smem

def Holds (x : LowerObservation.Input) (f : Func) (depth : Nat) (ir : IRState) : Prop :=
  depth ≠ 1 ∨ ¬ keyHelper f.name ∨
    (MachineHelperBounds.Region x.initStackSp (ir.vregs 0) 32 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs 1) 32)

def CallRegions (x : LowerObservation.Input) : Prop :=
  ∀ {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {dst : Option VReg} {name : String} {args : Array VReg}
    {rest : List Stmt} {ir : IRState} {env : SvmMeta} {hf : Func},
    Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: rest)) ir env →
    findHelper? program.helpers.toList name = some hf →
    keyHelper hf.name →
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 32 ∧
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 1) 32

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8)
    (d0 : dst ≠ some 0) (d1 : dst ≠ some 1) :
    (retState ir dst value mem).vregs 0 = ir.vregs 0 ∧
    (retState ir dst value mem).vregs 1 = ir.vregs 1 := by
  cases dst with
  | none => exact ⟨rfl,rfl⟩
  | some d =>
    have ne0 : 0 ≠ d := by intro eq; exact d0 (by simp [eq])
    have ne1 : 1 ≠ d := by intro eq; exact d1 (by simp [eq])
    exact ⟨by simp only [retState, IRState.setVReg_ne _ d 0 _ ne0,
        IRState.setMem_vregs],
      by simp only [retState, IRState.setVReg_ne _ d 1 _ ne1,
        IRState.setMem_vregs]⟩

/-- Key helper parameter regions survive every internal instruction and block
edge, conditional only on the actual entry call arguments. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (calls : CallRegions x)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x f depth ir := by
  induction reach with
  | entry => exact Or.inl (by omega)
  | body _ _ ih => exact ih
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | notKey | ⟨v0,v1⟩
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl notKey)
    · by_cases dOne : d = 1
      · subst d
        by_cases key : keyHelper f.name
        · have ab := absent previous key
          have e0 := evalIRStmt_vreg_of_defReg_ne _ _ _ _ ab.1 run
          have e1 := evalIRStmt_vreg_of_defReg_ne _ _ _ _ ab.2 run
          exact Or.inr (Or.inr ⟨by rw [e0]; exact v0,
            by rw [e1]; exact v1⟩)
        · exact Or.inr (Or.inl key)
      · exact Or.inl dOne
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with nonzero | notKey | ⟨v0,v1⟩
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl notKey)
    · by_cases dOne : d = 1
      · subst d
        by_cases key : keyHelper f.name
        · have ab := returned ir dst rv mem' (absent previous key).1
            (absent previous key).2
          exact Or.inr (Or.inr ⟨by rw [ab.1]; exact v0,
            by rw [ab.2]; exact v1⟩)
        · exact Or.inr (Or.inl key)
      · exact Or.inl dOne
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
      ⟨_,_,_,_,_,leaf⟩
    · subst d
      by_cases key : keyHelper hf.name
      · exact Or.inr (Or.inr (calls previous found key))
      · exact Or.inr (Or.inl key)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with nonzero | notKey | ⟨v0,v1⟩
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl notKey)
    · by_cases dOne : d = 1
      · subst d
        by_cases key : keyHelper f.name
        · have ab := returned ir dst rv mem' (absent previous key).1
            (absent previous key).2
          exact Or.inr (Or.inr ⟨by rw [ab.1]; exact v0,
            by rw [ab.2]; exact v1⟩)
        · exact Or.inr (Or.inl key)
      · exact Or.inl dOne
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with nonzero | notKey | ⟨v0,v1⟩
    · exact Or.inl nonzero
    · exact Or.inr (Or.inl notKey)
    · by_cases dOne : d = 1
      · subst d
        by_cases key : keyHelper f.name
        · have member : f ∈ program.helpers.toList := by
            rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
              ⟨helper,_,_,_,_,_⟩
            · omega
            · exact helper
          have source := block_absent f member key b (List.mem_of_find?_eq_some found)
          have destination := block_absent f member key tb (List.mem_of_find?_eq_some target)
          have post0 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 0 (fun s hs => (source.2.2 s hs).1) run
          have post1 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 1 (fun s hs => (source.2.2 s hs).2) run
          have bind0 := MachineRegisterFacts.parameters_preserve post tb.params args 0 destination.1
          have bind1 := MachineRegisterFacts.parameters_preserve post tb.params args 1 destination.2.1
          exact Or.inr (Or.inr ⟨by rw [bind0,post0]; exact v0,
            by rw [bind1,post1]; exact v1⟩)
        · exact Or.inr (Or.inl key)
      · exact Or.inl dOne

/-- All ordinary key comparison/copy helper accesses are spill-safe once their
actual entry calls supply two authenticated 32-byte pointer regions. -/
theorem reached_access {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {s : Stmt} {rest : List Stmt}
    (calls : CallRegions x)
    (reach : Reach program entryCert helperCerts x f fc 1 saved
      (.stmts (s :: rest)) ir env)
    (key : keyHelper f.name)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  have regions : MachineHelperBounds.Region x.initStackSp (ir.vregs 0) 32 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs 1) 32 := by
    rcases reached calls reach with dNe | notKey | both
    · exact False.elim (dNe rfl)
    · exact False.elim (notKey key)
    · exact both
  have primary := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 0) 32
    room below regions.1
  have secondary := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 1) 32
    room below regions.2
  have width0 : MachineHelperBounds.width f 0 = 32 := by
    rcases key with eq | copy
    · simp [MachineHelperBounds.width, eq]
    · simp [MachineHelperBounds.width, copy]
  have width1 : MachineHelperBounds.width f 1 = 32 := by
    rcases key with eq | copy
    · simp [MachineHelperBounds.width, eq]
    · simp [MachineHelperBounds.width, copy]
  have widthOther (base : VReg) (n0 : base ≠ 0) (n1 : base ≠ 1) :
      MachineHelperBounds.width f base = 0 := by
    rcases key with eq | copy
    · simp [MachineHelperBounds.width, eq, n0, n1]
    · simp [MachineHelperBounds.width, copy, n0, n1]
  apply MachineHelperBounds.reached_helper_site reach
  · intro base
    by_cases b0 : base = 0
    · subst base
      rw [width0, privateEq]
      exact primary.2
    · by_cases b1 : base = 1
      · subst base
        rw [width1, privateEq]
        exact secondary.2
      · rw [widthOther base b0 b1]
        intro a inside
        change (ir.vregs base).toNat ≤ a.toNat ∧
          a.toNat < (ir.vregs base).toNat at inside
        omega
  · intro base
    by_cases b0 : base = 0
    · subst base
      rw [width0]
      exact primary.1
    · by_cases b1 : base = 1
      · subst base
        rw [width1]
        exact secondary.1
      · rw [widthOther base b0 b1]
        exact Nat.le_of_lt (ir.vregs base).toNat_lt

end VaultV1.Proofs.MachineKeyHelperPersistence
