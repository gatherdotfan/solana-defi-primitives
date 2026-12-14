import VaultV1.Proofs.MachineSyscallInventory

open LeanSVM LeanSVM.Compiler
open ProgramRefinement LowerSyscallFraming
namespace VaultV1.Proofs.MachineStackAccess
open ArtifactMachine
open LowerObservation LowerProofs CompileProofs CertifiedAdmissibility
open MachineFrameGeometry

/-- Source IR stack accesses must stay inside the 448-byte source workspace.
The 120-byte compiler spill region starts immediately below it. -/
def stackFits : Stmt → Bool
  | .loadStack sz _ off | .storeStack sz off _ | .storeStackImm sz off _ =>
      decide (0 ≤ 448 + off.toInt) &&
      decide (448 + off.toInt + memSizeNat sz ≤ 448)
  | _ => true

/-- Finite certificate over every actual optimized entry statement. -/
theorem entry_stack_fits :
    program.entry.blocks.toList.all (fun b => b.stmts.toList.all stackFits) = true := by
  decide +kernel

/-- The six actual helpers have no source stack load or store. -/
def noStackAccess : Stmt → Bool
  | .loadStack .. | .storeStack .. | .storeStackImm .. => false
  | _ => true

def isStackAccess : Stmt → Bool
  | .loadStack .. | .storeStack .. | .storeStackImm .. => true
  | _ => false

noncomputable def entryStackAccessCount : Nat :=
  program.entry.blocks.toList.foldl
    (fun count b => count + (b.stmts.toList.filter (fun s => isStackAccess s)).length) 0

theorem entry_stack_access_count : entryStackAccessCount = 55 := by decide +kernel

theorem helpers_have_no_stack_access :
    program.helpers.toList.all (fun f =>
      f.blocks.toList.all (fun b => b.stmts.toList.all noStackAccess)) = true := by
  decide +kernel

def noRodataLoad : Stmt → Bool
  | .rodataLoad .. => false
  | _ => true

theorem entry_has_no_rodata_load :
    program.entry.blocks.toList.all (fun b => b.stmts.toList.all noRodataLoad) = true := by
  decide +kernel

theorem helpers_have_no_rodata_load :
    program.helpers.toList.all (fun f =>
      f.blocks.toList.all (fun b => b.stmts.toList.all noRodataLoad)) = true := by
  decide +kernel

private theorem no_stack_implies_fits (s : Stmt)
    (none : noStackAccess s = true) : stackFits s = true := by
  cases s <;> simp [noStackAccess, stackFits] at none ⊢

/-- Every reached stack access in the actual artifact lies in the source
workspace; helper functions contain no such access. -/
theorem reached_stack_fits {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env) : stackFits s = true := by
  obtain ⟨b, bMember, pre, eq⟩ := MachineSyscallInventory.reached_origin reach
  have sMember : s ∈ b.stmts.toList := by rw [eq]; simp
  rcases MachineReach.shape reach with ⟨func, _, _, _, _⟩ |
    ⟨helper, _, _, _, _, _⟩
  · rw [func] at bMember
    have block := List.all_eq_true.mp entry_stack_fits b bMember
    exact List.all_eq_true.mp block s sMember
  · have blocks := List.all_eq_true.mp helpers_have_no_stack_access f helper
    have stmts := List.all_eq_true.mp blocks b bMember
    exact no_stack_implies_fits s (List.all_eq_true.mp stmts s sMember)

/-- No reached statement uses an unguarded rodata table load. -/
theorem reached_no_rodata_load {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env) : noRodataLoad s = true := by
  obtain ⟨b, bMember, pre, eq⟩ := MachineSyscallInventory.reached_origin reach
  have sMember : s ∈ b.stmts.toList := by rw [eq]; simp
  rcases MachineReach.shape reach with ⟨func, _, _, _, _⟩ |
    ⟨helper, _, _, _, _, _⟩
  · rw [func] at bMember
    have block := List.all_eq_true.mp entry_has_no_rodata_load b bMember
    exact List.all_eq_true.mp block s sMember
  · have blocks := List.all_eq_true.mp helpers_have_no_rodata_load f helper
    have stmts := List.all_eq_true.mp blocks b bMember
    exact List.all_eq_true.mp stmts s sMember

private theorem reached_stack_pointer {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env) (stack : isStackAccess s = true) :
    ir.stackPtr = x.initStackSp := by
  rcases MachineReach.shape reach with ⟨_, _, _, _, pointer⟩ |
    ⟨helper, _, _, _, _, _⟩
  · exact pointer
  · obtain ⟨b, bMember, pre, eq⟩ := MachineSyscallInventory.reached_origin reach
    have sMember : s ∈ b.stmts.toList := by rw [eq]; simp
    have blocks := List.all_eq_true.mp helpers_have_no_stack_access f helper
    have stmts := List.all_eq_true.mp blocks b bMember
    have noStack := List.all_eq_true.mp stmts s sMember
    cases s <;> simp [noStackAccess, isStackAccess] at noStack stack

private theorem stack_address (sp : UInt64) (off : Int16) (k : Nat)
    (lower : -448 ≤ off.toInt) :
    sp + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k =
      sp - 448 + UInt64.ofNat ((448 + off.toInt).toNat + k) := by
  let offset := (448 + off.toInt).toNat
  have offsetInt : (offset : Int) = 448 + off.toInt := by dsimp [offset]; omega
  have signed : off.toInt + (k : Int) = -448 + ((offset + k : Nat) : Int) := by
    omega
  calc
    sp + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k =
        sp + UInt64.ofInt (off.toInt + (k : Int)) := by
          rw [LowerHelperABI.signExt16_ofInt, ← ofInt_nat k,
            UInt64.add_assoc, UInt64.ofInt_add]
    _ = sp + UInt64.ofInt (-448 + ((offset + k : Nat) : Int)) := by rw [signed]
    _ = sp - 448 + UInt64.ofNat (offset + k) := by
          rw [UInt64.ofInt_add, ofInt_nat]
          have neg : UInt64.ofInt (-448) = -(448 : UInt64) := by decide +kernel
          rw [neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]

private theorem stack_byte_safe (sp : UInt64) (room : 568 ≤ sp.toNat)
    (sz : LeanSVM.SBPF.MemSize) (off : Int16) (k : Nat)
    (fits : decide (0 ≤ 448 + off.toInt) &&
      decide (448 + off.toInt + memSizeNat sz ≤ 448) = true)
    (byte : k < memSizeNat sz) :
    ¬ privateRegion sp (sp + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k) := by
  have conditions : 0 ≤ 448 + off.toInt ∧
      448 + off.toInt + memSizeNat sz ≤ 448 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using fits
  have low : 0 ≤ 448 + off.toInt := by
    exact conditions.1
  have high : 448 + off.toInt + memSizeNat sz ≤ 448 := by
    exact conditions.2
  let offset := (448 + off.toInt).toNat
  have offsetBound : offset + memSizeNat sz ≤ 448 := by dsimp [offset]; omega
  have workspace := workspace_buffer sp room offset (memSizeNat sz) offsetBound
  let base := sp - 448 + UInt64.ofNat offset
  have byteNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have sizeBound : memSizeNat sz ≤ 8 := by cases sz <;> decide
    omega
  have addressNat : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, byteNat, Nat.mod_eq_of_lt]
    have bound := workspace.1
    have spBound := sp.toNat_lt
    dsimp [base] at bound ⊢
    omega
  have addressEq : sp - 448 + UInt64.ofNat (offset + k) = base + UInt64.ofNat k := by
    dsimp [base]
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  rw [stack_address sp off k (by omega)]
  apply workspace.2
  dsimp [Buffer]
  rw [addressEq, addressNat]
  change base.toNat ≤ base.toNat + k ∧
    base.toNat + k < base.toNat + memSizeNat sz
  omega

/-- Every reached source stack access is disjoint from the actual compiler
spill interval. This covers all 55 optimized entry stack loads/stores; helper
functions have none. -/
theorem reached_stack_disjoint {x : Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (s :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat) (stack : isStackAccess s = true) :
    stmtMemDisjointFromSpills (privateRegion x.initStackSp) ir s := by
  have pointer := reached_stack_pointer reach stack
  have fits := reached_stack_fits reach
  cases s <;> simp [isStackAccess] at stack
  all_goals
    simp only [stackFits] at fits
    simp only [stmtMemDisjointFromSpills]
    intro k byte
    rw [pointer]
    exact stack_byte_safe x.initStackSp room _ _ k fits byte

end VaultV1.Proofs.MachineStackAccess
