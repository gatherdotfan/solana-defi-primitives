import VaultV1.Proofs.MachineZeroWordsLoopBound

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineZeroWordsStep
open ArtifactMachine

def storeTail : List Stmt := [.storeImm .b8 8 0 0,
  .binImm .add64 10 4 8, .binImm .add64 12 5 (-1)]

/-- In the actual helper CFG, the store suffix can be reached by a plain
statement step only from the address computation at the start of block 2. -/
theorem store_predecessor (b : Block)
    (member : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList)
    (pre : List Stmt) (s : Stmt)
    (equation : b.stmts.toList = pre ++ s :: storeTail) :
    s = .binOp .add64 8 0 4 ∧ pre = [] := by
  simp [MachineZeroWordsShape.zeroFunction] at member
  rcases member with rfl | rfl | rfl | rfl
  · have lens := congrArg List.length equation
    simp [storeTail] at lens
  · have lens := congrArg List.length equation
    simp [storeTail] at lens
  · have lens := congrArg List.length equation
    simp [storeTail] at lens
    subst pre
    have first : Stmt.binOp .add64 8 0 4 = s := by
      simpa [storeTail] using equation
    exact ⟨first.symm,rfl⟩
  · have lens := congrArg List.length equation
    simp [storeTail] at lens

/-- The sole ordinary memory instruction in this helper is the eight-byte
store, and its reached suffix is exactly `storeTail`. -/
theorem ordinary_site (b : Block)
    (member : b ∈ MachineZeroWordsShape.zeroFunction.blocks.toList)
    (pre : List Stmt) (s : Stmt) (rest : List Stmt)
    (equation : b.stmts.toList = pre ++ s :: rest)
    (ordinary : MachineHelperBounds.ordinaryAccess s = true) :
    s :: rest = storeTail := by
  have checked : MachineZeroWordsShape.zeroFunction.blocks.toList.all
      (fun b => b.stmts.toList.all fun t =>
        !MachineHelperBounds.ordinaryAccess t ||
          decide (t = Stmt.storeImm .b8 8 0 0)) = true := by decide +kernel
  have smem : s ∈ b.stmts.toList := by rw [equation]; simp
  have chk := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s smem
  have only : s = .storeImm .b8 8 0 0 := by
    simp only [ordinary, Bool.not_true, Bool.false_or] at chk
    exact of_decide_eq_true chk
  subst s
  simp [MachineZeroWordsShape.zeroFunction] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    cases pre with
    | nil => simp_all
    | cons a pre =>
      cases pre with
      | nil => simp_all [storeTail]
      | cons a pre =>
        cases pre with
        | nil => simp_all
        | cons a pre =>
          cases pre with
          | nil => simp_all
          | cons a pre => simp_all

/-- The first statement of the helper store block computes the exact address
used by the following store without altering its loop variables. -/
theorem first_store_setup {ir post : IRState}
    (run : evalIRStmt (.binOp .add64 8 0 4) ir = some post) :
    post.vregs 0 = ir.vregs 0 ∧
      post.vregs 4 = ir.vregs 4 ∧
      post.vregs 5 = ir.vregs 5 ∧
      post.vregs 8 = ir.vregs 0 + ir.vregs 4 := by
  change some (ir.setVReg 8 (Proofs.evalBinOp .add64 (ir.vregs 0) (ir.vregs 4))) =
    some post at run
  cases run
  simp [IRState.setVReg, Proofs.evalBinOp, Proofs.evalAlu64,
    BinOp.is32, BinOp.toAluOp]

/-- The actual store instruction avoids compiler spills whenever its live
loop registers satisfy the proved 18-word invariant and its first arithmetic
statement supplied the store address. -/
theorem store_safe {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (ir : IRState)
    (base : ir.vregs 0 = accPtr x.ptr specs 0 + UInt64.ofNat 88)
    (state : MachineZeroWordsLoopBound.State (ir.vregs 4) (ir.vregs 5))
    (nonzero : ir.vregs 5 ≠ 0)
    (address : ir.vregs 8 = ir.vregs 0 + ir.vregs 4) :
    stmtMemDisjointFromSpills x.privateRegion ir (.storeImm .b8 8 0 0) := by
  have region := MachineZeroWordsLoopBound.active_word layout headroom state nonzero
  rw [← base, ← address] at region
  have safe := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 8) 8
    room below region
  change ∀ k < 8, ¬ x.privateRegion
    (ir.vregs 8 + LeanSVM.Compiler.Proofs.signExt16 0 + UInt64.ofNat k)
  intro k lt
  rw [privateEq]
  have noWrap : (ir.vregs 8).toNat + k < 2 ^ 64 := by omega
  have addrNat := u64_add_ofNat_toNat_noWrap (a := ir.vregs 8) (k := k) noWrap
  apply safe.2
  change (ir.vregs 8).toNat ≤
      (ir.vregs 8 + LeanSVM.Compiler.Proofs.signExt16 0 + UInt64.ofNat k).toNat ∧
    (ir.vregs 8 + LeanSVM.Compiler.Proofs.signExt16 0 + UInt64.ofNat k).toNat <
      (ir.vregs 8).toNat + 8
  simp only [show LeanSVM.Compiler.Proofs.signExt16 0 = 0 by rfl,
    UInt64.add_zero, addrNat]
  omega

/-- Executing the actual optimized store block advances its two loop
registers exactly as the arithmetic invariant expects. -/
theorem store_block_values {fuel : Nat} {ir post : IRState}
    {env final : SvmMeta}
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (MachineZeroWordsShape.zeroFunction.blocks[2]!).stmts.toList ir env =
        some (post, final)) :
    post.vregs 0 = ir.vregs 0 ∧
      post.vregs 10 = ir.vregs 4 + 8 ∧
      post.vregs 12 = ir.vregs 5 - 1 ∧ final = env := by
  simp [MachineZeroWordsShape.zeroFunction, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt] at run
  cases run
  simp [IRState.setVReg, Proofs.evalBinOp, Proofs.evalBinImm, Proofs.evalAlu64,
    BinOp.is32, BinOp.toAluOp,
    show Proofs.signExt32 8 = 8 by decide,
    show Proofs.signExt32 (-1) = -(1 : UInt64) by decide,
    UInt64.add_neg_eq_sub]

/-- Entering the store block is guarded by a nonzero remaining word count. -/
theorem store_branch_nonzero {ir : IRState} {args : Array VReg}
    (run : evalIRTerm (MachineZeroWordsShape.zeroFunction.blocks[1]!).term ir =
      .jump 2 args) : ir.vregs 5 ≠ 0 := by
  simp [MachineZeroWordsShape.zeroFunction, evalIRTerm, CmpOp.evalU64,
    show Proofs.signExt32 0 = 0 by rfl] at run
  intro eq
  simp [eq] at run

/-- The exit branch is taken only after all words have been consumed. -/
theorem exit_branch_zero {ir : IRState} {args : Array VReg}
    (run : evalIRTerm (MachineZeroWordsShape.zeroFunction.blocks[1]!).term ir =
      .jump 3 args) : ir.vregs 5 = 0 := by
  simp [MachineZeroWordsShape.zeroFunction, evalIRTerm, CmpOp.evalU64,
    show Proofs.signExt32 0 = 0 by rfl] at run
  by_cases eq : ir.vregs 5 = 0
  · exact eq
  · simp [eq] at run

end VaultV1.Proofs.MachineZeroWordsStep
