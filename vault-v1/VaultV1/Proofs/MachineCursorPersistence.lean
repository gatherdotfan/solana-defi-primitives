import VaultV1.Proofs.MachineCursorRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorPersistence
open ArtifactMachine

def cursorName : String := "LeanSVM.AccountView.nextCursor"

def cursorCall : Stmt → Bool
  | .call _ "fn_0_" _ => true
  | _ => false

noncomputable def entryCursorCallCount : Nat :=
  program.entry.blocks.toList.foldl (fun n b =>
    n + (b.stmts.toList.filter cursorCall).length) 0

/-- The optimized entry has fourteen static cursor calls: one traversal call,
three in the withdrawal parser, eight in the creation parser, and one in each
unreachable generic continuation loop. -/
theorem entry_cursor_call_count : entryCursorCallCount = 14 := by decide +kernel

theorem checked_cursor_blocks : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s =>
      !cursorCall s || [4,19,22,102,105].contains b.id)) = true := by
  decide +kernel

def stable (f : Func) : Bool :=
  if f.name == cursorName then
    f.labelPrefix == "fn_0_" && f.params == #[0] &&
    f.blocks.toList.all (fun b =>
      !b.params.contains 0 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0))
  else true

theorem checked : program.helpers.toList.all stable = true := by decide +kernel

private theorem fields (f : Func) (member : f ∈ program.helpers.toList)
    (name : f.name = cursorName) :
    f.labelPrefix = "fn_0_" ∧ f.params = #[0] ∧
    f.blocks.toList.all (fun b =>
      !b.params.contains 0 &&
      b.stmts.toList.all (fun s => s.defReg? != some 0)) = true := by
  have h := List.all_eq_true.mp checked f member
  simp only [stable, name, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq] at h
  simpa only [and_assoc] using h

private theorem block_absent (f : Func) (fmem : f ∈ program.helpers.toList)
    (name : f.name = cursorName) (b : Block) (bmem : b ∈ f.blocks.toList) :
    0 ∉ b.params.toList ∧
    (∀ s ∈ b.stmts.toList, s.defReg? ≠ some 0) := by
  have block := List.all_eq_true.mp (fields f fmem name).2.2 b bmem
  obtain ⟨p0,stmts⟩ := Bool.and_eq_true_iff.mp block
  constructor
  · intro member
    have yes := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at yes
    rw [yes] at p0
    cases p0
  · intro s member
    have statement := List.all_eq_true.mp stmts s member
    simpa only [bne_iff_ne] using statement

private theorem absent {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved
      (.stmts (s :: rest)) ir env)
    (name : f.name = cursorName) : s.defReg? ≠ some 0 := by
  have fmem : f ∈ program.helpers.toList := by
    rcases MachineReach.shape reach with ⟨_, _, dZero, _, _⟩ | ⟨member, _, _, _, _, _⟩
    · omega
    · exact member
  obtain ⟨b, bmem, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  have smem : s ∈ b.stmts.toList := by rw [equation]; simp
  exact (block_absent f fmem name b bmem).2 s smem

def Holds (x : LowerObservation.Input) (f : Func) (depth : Nat) (ir : IRState) : Prop :=
  depth ≠ 1 ∨ f.name ≠ cursorName ∨
    MachineHelperBounds.Region x.initStackSp (ir.vregs 0) 88

/-- A precise remaining call-site obligation: every actual entry call to the
cursor helper must supply an authenticated 88-byte initial parameter. -/
def CallRegions (x : LowerObservation.Input) : Prop :=
  ∀ {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {dst : Option VReg} {name : String} {args : Array VReg}
    {rest : List Stmt} {ir : IRState} {env : SvmMeta} {hf : Func},
    Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: rest)) ir env →
    findHelper? program.helpers.toList name = some hf →
    hf.name = cursorName →
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState hf (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 88

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 0) :
    (retState ir dst value mem).vregs 0 = ir.vregs 0 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 0 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 0 _ ne, IRState.setMem_vregs]

/-- Once actual cursor call arguments satisfy `CallRegions`, every reachable
cursor-helper statement retains the region fact. This also handles helper
block jumps and arbitrary entry-host effects without assuming their result. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (calls : CallRegions x)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x f depth ir := by
  induction reach with
  | entry => exact Or.inl (by omega)
  | body _ _ ih => exact ih
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with dNe | nNe | region
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = cursorName
        · have eq := evalIRStmt_vreg_of_defReg_ne _ _ _ _
            (absent previous fName) run
          exact Or.inr (Or.inr (by rw [eq]; exact region))
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with dNe | nNe | region
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = cursorName
        · have eq := returned ir dst rv mem' (absent previous fName)
          exact Or.inr (Or.inr (by rw [eq]; exact region))
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne
  | @callee f fc d saved dst name args rest ir env hf hc previous found arity cert nameEq ih =>
    rcases MachineReach.shape previous with ⟨_, _, dZero, _, _⟩ | ⟨_, _, _, _, _, leaf⟩
    · subst d
      by_cases helperName : hf.name = cursorName
      · exact Or.inr (Or.inr (calls previous found helperName))
      · exact Or.inr (Or.inl helperName)
    · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with dNe | nNe | region
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = cursorName
        · have eq := returned ir dst rv mem' (absent previous fName)
          exact Or.inr (Or.inr (by rw [eq]; exact region))
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with dNe | nNe | region
    · exact Or.inl dNe
    · exact Or.inr (Or.inl nNe)
    · by_cases dOne : d = 1
      · subst d
        by_cases fName : f.name = cursorName
        · have fmem : f ∈ program.helpers.toList := by
            rcases MachineReach.shape previous with ⟨_, _, dZero, _, _⟩ | ⟨member, _, _, _, _, _⟩
            · omega
            · exact member
          have source := block_absent f fmem fName b (List.mem_of_find?_eq_some found)
          have destination := block_absent f fmem fName tb (List.mem_of_find?_eq_some target)
          have post0 := MachineFirstAccount.statements_keep_register program solanaSyscallSem
            fuel b.stmts.toList ir post env env' 0 source.2 run
          have bind0 := MachineRegisterFacts.parameters_preserve post tb.params args 0 destination.1
          exact Or.inr (Or.inr (by rw [bind0, post0]; exact region))
        · exact Or.inr (Or.inl fName)
      · exact Or.inl dOne

/-- The conditional call-region invariant discharges both actual cursor loads. -/
theorem reached_access {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {s : Stmt} {rest : List Stmt}
    (calls : CallRegions x)
    (reach : Reach program entryCert helperCerts x f fc 1 saved
      (.stmts (s :: rest)) ir env)
    (name : f.name = cursorName)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  rcases reached calls reach with dNe | nNe | region
  · exact False.elim (dNe rfl)
  · exact False.elim (nNe name)
  · exact MachineCursorRegion.reached_cursor_site reach name privateEq room below region

end VaultV1.Proofs.MachineCursorPersistence
