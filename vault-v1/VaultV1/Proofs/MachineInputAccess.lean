import VaultV1.Proofs.MachineInputRegister
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineInputAccess
open ArtifactMachine MachineFrameGeometry MachineDynamicAccess

def basedOnInput : Stmt → Bool
  | .load _ _ base _ | .store _ base _ _ | .storeImm _ base _ _ => base == 0
  | _ => false

def fitsInput : Stmt → Bool
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
    if base == 0 then decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 240) else true
  | _ => true

/-- The actual input-based accesses all lie within the first 240 bytes. -/
theorem checked : program.entry.blocks.toList.all (fun b => b.stmts.toList.all fitsInput) = true := by
  decide +kernel

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter basedOnInput).length) 0

theorem actual_count : count = 16 := by decide +kernel

private theorem byte_bound (input : Ptr) (sz : SBPF.MemSize) (off : Int16)
    (above : ACC_MEM_LO.toNat ≤ input.toNat) (bound : input.toNat + 240 ≤ 2 ^ 64)
    (fits : 0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 240)
    (k : Nat) (inside : k < memSizeNat sz) :
    ACC_MEM_LO.toNat ≤ (input + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k).toNat := by
  have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
  have address : input + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k =
      input + UInt64.ofNat (off.toInt.toNat + k) := by
    rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, ofInt_nat, UInt64.add_assoc, UInt64.ofNat_add]
    simp only [Int.toNat_natCast]
  rw [address, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Sixteen actual ordinary accesses are safe from the initial pointer bounds
alone. The original pointer equality is derived over Reach, not assumed from
its static register name. Helper-local register zero is excluded explicitly. -/
theorem reached_bounds {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (inputBased : basedOnInput s = true)
    (above : ACC_MEM_LO.toNat ≤ x.ptr.toNat) (bound : x.ptr.toNat + 240 ≤ 2 ^ 64) :
    DynamicAccountBounds ir s := by
  have value : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  have func : f = program.entry := by
    rcases MachineReach.shape reach with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
    · exact func
    · omega
  obtain ⟨b, member, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  rw [func] at member
  have statement : s ∈ b.stmts.toList := by rw [equation]; simp
  have fits := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s statement
  cases s <;> simp only [basedOnInput, beq_iff_eq, Bool.false_eq_true] at inputBased
  all_goals subst inputBased
  all_goals
    simp only [fitsInput, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at fits
    intro k inside
    change ACC_MEM_LO.toNat ≤ (ir.vregs 0 + _ + UInt64.ofNat k).toNat
    rw [value]
    exact byte_bound _ _ _ above bound fits k inside

/-- The fixed account-memory base used by the real serializer meets both
geometric premises without a transaction-success or parser-success assumption. -/
theorem serialized_base : ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat + 240 ≤ 2 ^ 64 := by
  decide +kernel

end VaultV1.Proofs.MachineInputAccess
