import VaultV1.Proofs.MachineStackAccess

open LeanSVM LeanSVM.Compiler
open ProgramRefinement LowerObservation LowerProofs CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineDynamicAccess
open ArtifactMachine MachineFrameGeometry MachineStackAccess

def isDynamicAccess : Stmt → Bool
  | .load .. | .store .. | .storeImm .. => true
  | _ => false

noncomputable def entryDynamicAccessCount : Nat :=
  program.entry.blocks.toList.foldl
    (fun count b => count + (b.stmts.toList.filter (fun s => isDynamicAccess s)).length) 0

theorem entry_dynamic_access_count : entryDynamicAccessCount = 95 := by decide +kernel

/-- Exact remaining account-region condition for an ordinary IR memory access.
It concerns the address actually read or written, including its access width. -/
def DynamicAccountBounds (ir : IRState) : Stmt → Prop
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
      ∀ k < memSizeNat sz, ACC_MEM_LO.toNat ≤
        (ir.vregs base + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k).toNat
  | _ => True

/-- Given account-region bounds for ordinary loads/stores, all reached memory
accesses are disjoint from the actual compiler spill interval. Stack accesses
are proved independently; the optimized artifact has no rodata table loads. -/
theorem reached_access {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (dynamic : DynamicAccountBounds ir s) :
    stmtMemDisjointFromSpills (privateRegion x.initStackSp) ir s := by
  cases s <;>
    solve
      | exact reached_stack_disjoint reach room (by rfl)
      | (have noTable := reached_no_rodata_load reach
         simp [noRodataLoad] at noTable)
      | (intro k byte
         exact account_visible x.initStackSp _ room below (dynamic k byte))
      | trivial

end VaultV1.Proofs.MachineDynamicAccess
