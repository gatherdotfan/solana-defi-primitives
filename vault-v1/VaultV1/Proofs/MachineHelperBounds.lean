import VaultV1.Proofs.MachineStackAccess

open LeanSVM LeanSVM.Compiler
open LeanSVM.Verify LeanSVM.Compiler.LowerSyscallFraming
open ProgramRefinement ProgramBlockRefinement CompileProofs LowerProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineHelperBounds
open ArtifactMachine MachineFrameGeometry

def width (f : Func) (base : VReg) : Nat :=
  if f.name == "LeanSVM.AccountView.nextCursor" then
    if base == 0 then 88 else 0
  else if f.name == "LeanSVM.pubkeyEq" then
    if base == 0 || base == 1 then 32 else 0
  else if f.name == "LeanSVM.CPI.writeAccountInfo" then
    if base == 0 then 56 else if base == 1 then 88 else 0
  else if f.name == "LeanSVM.pubkeyCopy" then
    if base == 0 || base == 1 then 32 else 0
  else if f.name == "LeanSVM.CPI.zeroWords" then
    if base == 8 then 8 else 0
  else 0

def fits (f : Func) : Stmt → Bool
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
    decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ width f base)
  | .loadStack .. | .storeStack .. | .storeStackImm .. | .rodataLoad .. => false
  | _ => true

theorem checked : program.helpers.toList.all (fun f =>
    f.blocks.toList.all (fun b => b.stmts.toList.all (fits f))) = true := by
  decide +kernel

def ordinaryAccess : Stmt → Bool
  | .load .. | .store .. | .storeImm .. => true
  | _ => false

noncomputable def ordinaryCount : Nat := program.helpers.toList.foldl
  (fun total f => total + f.blocks.toList.foldl
    (fun n b => n + (b.stmts.toList.filter ordinaryAccess).length) 0) 0

theorem ordinary_count : ordinaryCount = 32 := by decide +kernel

private theorem byte_in_buffer (base : UInt64) (off : Int16) (sz bound k : Nat)
    (fits : 0 ≤ off.toInt ∧ off.toInt + sz ≤ bound)
    (noWrap : base.toNat + bound ≤ 2 ^ 64) (inside : k < sz) :
    Buffer base bound
      (base + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k) := by
  have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
  have address : base + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k =
      base + UInt64.ofNat (off.toInt.toNat + k) := by
    rw [LowerHelperABI.signExt16_ofInt, ← offsetInt,
      MachineFrameGeometry.ofInt_nat, UInt64.add_assoc, UInt64.ofNat_add]
    simp only [Int.toNat_natCast]
  change base.toNat ≤ (base + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k).toNat ∧
    (base + LeanSVM.Compiler.Proofs.signExt16 off + UInt64.ofNat k).toNat < base.toNat + bound
  rw [address, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Every static ordinary helper access is contained in the appropriate
argument or workspace buffer. This also kernel-checks that helpers contain no
source-stack or rodata memory operations. -/
theorem site_safe (f : Func) (ir : IRState) (s : Stmt)
    (fit : fits f s = true) (S : UInt64 → Prop)
    (buffers : ∀ base, BufferSeparated (ir.vregs base) (width f base) S)
    (noWrap : ∀ base, (ir.vregs base).toNat + width f base ≤ 2 ^ 64) :
    stmtMemDisjointFromSpills S ir s := by
  cases s <;> simp only [fits, stmtMemDisjointFromSpills] at fit ⊢
  all_goals first
    | contradiction
    | trivial
    | (rename_i sz _ base off
       intro k inside
       exact buffers base _ (byte_in_buffer (ir.vregs base) off (memSizeNat sz)
         (width f base) k (of_decide_eq_true fit) (noWrap base) inside))
    | (rename_i sz base off _
       intro k inside
       exact buffers base _ (byte_in_buffer (ir.vregs base) off (memSizeNat sz)
         (width f base) k (of_decide_eq_true fit) (noWrap base) inside))

/-- All 32 actual helper ordinary memory sites reduce to bounded visibility
of at most two current base-register buffers. The buffers must still be
derived from the reached entry call and its source account/workspace geometry. -/
theorem reached_helper_site {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved (.stmts (s :: rest)) ir env)
    (buffers : ∀ base, BufferSeparated (ir.vregs base) (width f base) x.privateRegion)
    (noWrap : ∀ base, (ir.vregs base).toNat + width f base ≤ 2 ^ 64) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  have fmem : f ∈ program.helpers.toList := by
    rcases MachineReach.shape reach with ⟨_, _, dZero, _, _⟩ | ⟨member, _, _, _, _, _⟩
    · omega
    · exact member
  obtain ⟨b, bmem, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  have smem : s ∈ b.stmts.toList := by rw [equation]; simp
  have fit := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked f fmem) b bmem) s smem
  exact site_safe f ir s fit x.privateRegion buffers noWrap

/-- A helper buffer is either in authenticated account memory or in the
source's 448-byte caller workspace. This is the provenance information that
must be carried from each actual entry call site into its helper frame. -/
def Region (sp p : UInt64) (n : Nat) : Prop :=
  (ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64) ∨
  ∃ off, p = sp - 448 + UInt64.ofNat off ∧ off + n ≤ 448

theorem region_safe (sp p : UInt64) (n : Nat)
    (room : 568 ≤ sp.toNat) (below : sp.toNat ≤ ACC_MEM_LO.toNat)
    (region : Region sp p n) :
    p.toNat + n ≤ 2 ^ 64 ∧ BufferSeparated p n (privateRegion sp) := by
  rcases region with ⟨above, bound⟩ | ⟨off, rfl, fits⟩
  · refine ⟨bound, ?_⟩
    intro a inside
    apply account_visible sp a room below
    change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at inside
    omega
  · have g := workspace_buffer sp room off n fits
    exact ⟨by have large := sp.toNat_lt; omega, g.2⟩

/-- The 32 reached helper sites are safe once their live base-register values
are proved to originate in those two actual memory regions. -/
theorem reached_helper_of_regions {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved (.stmts (s :: rest)) ir env)
    (privateEq : x.privateRegion = privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (regions : ∀ base, Region x.initStackSp (ir.vregs base) (width f base)) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  apply reached_helper_site reach
  · intro base
    rw [privateEq]
    exact (region_safe x.initStackSp (ir.vregs base) (width f base)
      room below (regions base)).2
  · intro base
    exact (region_safe x.initStackSp (ir.vregs base) (width f base)
      room below (regions base)).1

end VaultV1.Proofs.MachineHelperBounds
