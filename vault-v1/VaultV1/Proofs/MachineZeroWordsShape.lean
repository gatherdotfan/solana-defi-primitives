import VaultV1.Proofs.MachineKeySlotRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineZeroWordsShape
open ArtifactMachine

def zeroCall : Stmt → Bool
  | .call _ "fn_5_" _ => true
  | _ => false

noncomputable def callCount : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter zeroCall).length) 0

/-- The optimized entry has exactly one call to the outlined zeroing helper. -/
theorem call_count : callCount = 1 := by decide +kernel

/-- That call occurs only in the creation block, with the three concrete
register arguments observed in the compiled IR. -/
theorem checked_call : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s =>
      match s with
      | .call _ "fn_5_" args => b.id == 320 && args == #[600,317,601]
      | _ => true)) = true := by decide +kernel

/-- The actual helper has exactly the three parameter registers consumed by
the zeroing loop. -/
theorem checked_helper : program.helpers.toList.all (fun f =>
    if f.name == "LeanSVM.CPI.zeroWords" then
      f.labelPrefix == "fn_5_" && f.params == #[0,1,2]
    else true) = true := by decide +kernel

/-- Compact, kernel-checked presentation of the actual optimized helper CFG. -/
def zeroFunction : Func :=
{ name := "LeanSVM.CPI.zeroWords",
  labelPrefix := "fn_5_",
  isEntry := false,
  params := #[0,1,2],
  blocks := #[
    { id := 0, params := #[], stmts := #[], term := .jmp 1 #[1,2] },
    { id := 1, params := #[4,5], stmts := #[],
      term := .brCmpImm .ne 5 0 2 #[] 3 #[] },
    { id := 2, params := #[],
      stmts := #[.binOp .add64 8 0 4,
        .storeImm .b8 8 0 0,
        .binImm .add64 10 4 8,
        .binImm .add64 12 5 (-1)],
      term := .jmp 1 #[10,12] },
    { id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }],
  stackAllocBytes := 0,
  nextVReg := 14 }

theorem actual_helper : findHelper? program.helpers.toList "fn_5_" = some zeroFunction := by
  rfl

theorem unique_helper :
    program.helpers.toList.filter (fun f => f.name == "LeanSVM.CPI.zeroWords") =
      [zeroFunction] := by rfl

theorem identified (f : Func) (member : f ∈ program.helpers.toList)
    (name : f.name = "LeanSVM.CPI.zeroWords") : f = zeroFunction := by
  have filtered : f ∈ program.helpers.toList.filter
      (fun h => h.name == "LeanSVM.CPI.zeroWords") :=
    List.mem_filter.mpr ⟨member, by simp [name]⟩
  rw [unique_helper] at filtered
  simpa using filtered

/-- Any operationally reached zeroing call has the certified creation block
and argument vector. This is stronger than merely counting static sites. -/
theorem reached_call {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_5_" args :: rest)) ir env) :
    args = #[600,317,601] ∧
      ∃ b ∈ program.entry.blocks.toList, b.id = 320 ∧
        ∃ pre, b.stmts.toList = pre ++ .call dst "fn_5_" args :: rest := by
  have entry : f = program.entry := by
    rcases MachineReach.shape reach with ⟨entry,_,_,_,_⟩ |
      ⟨_,_,depthOne,_,_,_⟩
    · exact entry
    · omega
  subst f
  obtain ⟨b,member,pre,equation⟩ := MachineSyscallInventory.reached_origin reach
  have site : Stmt.call dst "fn_5_" args ∈ b.stmts.toList := by
    rw [equation]
    simp
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked_call b member)
    (.call dst "fn_5_" args) site
  change (b.id == 320 && args == #[600,317,601]) = true at check
  obtain ⟨blockEq,argsEq⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨eq_of_beq argsEq, b, member, eq_of_beq blockEq, pre, equation⟩

/-- The account data window cleared by 18 eight-byte stores is geometrically
outside the compiler's spill interval, assuming its live pointer is the
canonical first serialized account slot plus 88. -/
theorem first_account_window {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs) :
    MachineHelperBounds.Region x.initStackSp
      (accPtr x.ptr specs 0 + UInt64.ofNat 88) 144 :=
  MachineKeySlotRegion.slot_window layout headroom (Nat.zero_le _)
    (by omega) (by omega)

/-- Each of the 18 eight-byte words in the intended zeroing window is safe
individually; the helper-loop proof must show its store reaches only these
indices. -/
theorem first_account_word {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    {i : Nat} (inside : i < 18) :
    MachineHelperBounds.Region x.initStackSp
      (accPtr x.ptr specs 0 + UInt64.ofNat (88 + 8 * i)) 8 :=
  MachineKeySlotRegion.slot_window layout headroom (Nat.zero_le _)
    (by omega) (by omega)

end VaultV1.Proofs.MachineZeroWordsShape
