import VaultV1.Proofs.MachineZeroWordsShape
import VaultV1.Proofs.MachineRegisterSites

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerNarrowMask
namespace VaultV1.Proofs.MachineZeroWordsConstants
open ArtifactMachine MachineRegisterFacts MachineRegisterCertificate

/-- The zero offset is defined in block 180 and persists to the one call. -/
def table : Table :=
  ((List.range 140).map (fun n =>
    (n + 181, [.reg (.eqImm 317 0)])))

private theorem selected_check : program.entry.blocks.toList.all (fun b =>
    (atBlock table b.id).all selected) = true := by decide +kernel

private theorem params_check : program.entry.blocks.toList.all (fun b =>
    b.params.toList.all (fun r => !tracked.contains r)) = true := by decide +kernel

private theorem edges_check : program.entry.blocks.toList.all (fun b =>
    b.term.succs.toList.all fun target =>
      (atBlock table target).all fun fact =>
        (blockTransfer (atBlock table b.id) b.stmts.toList).contains fact) = true := by
  decide +kernel

theorem checked : check program.entry table = true := by decide +kernel

def zeroSite (s : Stmt) (facts : List NarrowFact) : Bool :=
  match s with
  | .call _ "fn_5_" args =>
    args == #[600,317,601] &&
    facts.contains (.reg (.eqImm 317 0)) &&
    facts.contains (.reg (.eqImm 601 18))
  | _ => true

theorem checked_site : program.entry.blocks.toList.all (fun b =>
    (MachineRegisterSites.scan (atBlock table b.id) b.stmts.toList).all
      (fun (s, fs) => zeroSite s fs)) = true := by decide +kernel

private theorem scan_prefix (fs : List NarrowFact) (pre : List Stmt)
    (s : Stmt) (rest : List Stmt) :
    (s, blockTransfer fs pre) ∈ MachineRegisterSites.scan fs (pre ++ s :: rest) := by
  induction pre generalizing fs with
  | nil => exact List.mem_cons_self
  | cons head pre ih => exact List.mem_cons_of_mem _ (ih (transfer fs head))

/-- At the one reached call the two scalar registers have their actual
compile-time values, despite arbitrary earlier successful host effects. -/
theorem reached_constants {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_5_" args :: rest)) ir env) :
    args = #[600,317,601] ∧ ir.vregs 317 = 0 ∧ ir.vregs 601 = 18 := by
  have inv := MachineRegisterCertificate.reached checked reach
  rcases inv with impossible | ⟨b,member,pre,equation,sound⟩
  · exact False.elim (impossible rfl)
  · have atSite := scan_prefix (atBlock table b.id) pre (.call dst "fn_5_" args) rest
    rw [← equation] at atSite
    have checkBlock := List.all_eq_true.mp checked_site b member
    have checkSite := List.all_eq_true.mp checkBlock _ atSite
    change (args == #[600,317,601] &&
      (blockTransfer (atBlock table b.id) pre).contains (.reg (.eqImm 317 0)) &&
      (blockTransfer (atBlock table b.id) pre).contains (.reg (.eqImm 601 18))) = true at checkSite
    simp only [Bool.and_eq_true] at checkSite
    obtain ⟨⟨argsEq,f317⟩,f601⟩ := checkSite
    have c317 := sound (.reg (.eqImm 317 0)) (List.contains_iff_mem.mp f317)
    have c601 := sound (.reg (.eqImm 601 18)) (List.contains_iff_mem.mp f601)
    exact ⟨eq_of_beq argsEq,c317,c601⟩

/-- The optimized call's data pointer is the canonical first serialized
account data window, derived from its live arithmetic and input register. -/
theorem reached_pointer {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_5_" args :: rest)) ir env) :
    ir.vregs 600 = accPtr x.ptr specs 0 + UInt64.ofNat 88 := by
  have scalar := MachineScalarSites.reached reach
    (.imm 600 .add64 0 96) (by simp [MachineScalarSites.required])
  change ir.vregs 600 = ir.vregs 0 + 96 at scalar
  have root : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  rw [root] at scalar
  calc
    ir.vregs 600 = x.ptr + 96 := scalar
    _ = accPtr x.ptr specs 0 + UInt64.ofNat 88 := by
      rw [SourceLayout.first_account]
      rw [UInt64.add_assoc, show (8 : UInt64) + UInt64.ofNat 88 = 96 by decide]

/-- At the actual reached call, the full 144-byte output window is separated
from compiler spills and the zero/count arguments are exactly 0 and 18. -/
theorem reached_window {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_5_" args :: rest)) ir env) :
    args = #[600,317,601] ∧ ir.vregs 317 = 0 ∧ ir.vregs 601 = 18 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs 600) 144 := by
  obtain ⟨argsEq,zero,count⟩ := reached_constants reach
  refine ⟨argsEq,zero,count,?_⟩
  rw [reached_pointer (specs := specs) reach]
  exact MachineZeroWordsShape.first_account_window layout headroom

/-- The actual helper frame receives the safe 144-byte buffer, zero offset
and count 18 through its compiled parameter binding. -/
theorem helper_entry {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_5_" args :: rest)) ir env) :
    let child := initFuncIRState MachineZeroWordsShape.zeroFunction
      (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes
    MachineHelperBounds.Region x.initStackSp (child.vregs 0) 144 ∧
      child.vregs 1 = 0 ∧ child.vregs 2 = 18 := by
  obtain ⟨argsEq,zero,count,region⟩ := reached_window layout headroom reach
  subst args
  simpa [initFuncIRState, MachineZeroWordsShape.zeroFunction,
    bindParallelVals, IRState.setVReg] using
    (show MachineHelperBounds.Region x.initStackSp (ir.vregs 600) 144 ∧
      ir.vregs 317 = 0 ∧ ir.vregs 601 = 18 from ⟨region,zero,count⟩)

end VaultV1.Proofs.MachineZeroWordsConstants
