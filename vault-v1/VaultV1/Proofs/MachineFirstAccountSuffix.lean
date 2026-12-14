import VaultV1.Proofs.MachineHelperCallRegister
import VaultV1.Proofs.MachineFirstAccount
import VaultV1.Proofs.MachineHelperBounds

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineFirstAccountSuffix
open ArtifactMachine

def Holds (x : LowerObservation.Input) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (b.id = 0 ∨ ir.vregs 5 = accPtr x.ptr [] 0)

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem step {x d s rest ir post}
    (held : Holds x d (.stmts (s :: rest)) ir)
    (effect : s.defReg? ≠ some 5 → post.vregs 5 = ir.vregs 5) :
    Holds x d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · rcases state with initial | value
      · exact Or.inl initial
      · by_cases initial : b.id = 0
        · exact Or.inl initial
        · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
          have check := List.all_eq_true.mp MachineFirstAccount.checked b member
          have noDefs := (Bool.and_eq_true_iff.mp check).2
          have guard : (b.id == 0) = false := by simp [initial]
          simp only [guard, Bool.false_or] at noDefs
          have absent : s.defReg? ≠ some 5 := by
            simpa using List.all_eq_true.mp noDefs s memberStmt
          exact Or.inr ((effect absent).trans value)

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 5) :
    (retState ir dst value mem).vregs 5 = ir.vregs 5 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 5 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 5 _ ne, IRState.setMem_vregs]

theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x depth loc ir := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
      by_cases initial : bid = 0
      · exact Or.inl (by simpa only [found_id found] using initial)
      · exact Or.inr (by simpa only [SourceLayout.first_account] using
          MachineFirstAccount.reached_first previous initial ([] : List SerializedAccSpec))
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun absent => evalIRStmt_vreg_of_defReg_ne _ _ _ _ absent run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | jump => exact Or.inr trivial

def writeCall : Stmt → Bool
  | .call _ "fn_3_" _ => true
  | _ => false

theorem checked_late : program.entry.blocks.toList.all (fun b =>
    if b.id == 0 then b.stmts.toList.all (fun s => !writeCall s) else true) = true := by
  decide +kernel

/-- The original authenticated first-account pointer survives through both
actual writeAccountInfo helper call sites, even after earlier host effects. -/
theorem reached_write_info_source {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_3_" args :: rest)) ir env) :
    ir.vregs 5 = accPtr x.ptr [] 0 := by
  rcases reached reach with impossible | ⟨b, member, pre, equation, initial | value⟩
  · exact False.elim (impossible rfl)
  · have site : .call dst "fn_3_" args ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp checked_late b member
    simp only [initial, beq_self_eq_true, ↓reduceIte] at check
    have bad := List.all_eq_true.mp check (.call dst "fn_3_" args) site
    simp only [writeCall, Bool.not_true, Bool.false_eq_true] at bad
  · exact value

/-- Both helper arguments at a live writeAccountInfo call have concrete
account/workspace provenance; helper-parameter transport remains separate. -/
theorem reached_write_info_regions {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_3_" args :: rest)) ir env)
    (above : ACC_MEM_LO.toNat ≤ x.ptr.toNat)
    (bound : x.ptr.toNat + 96 ≤ 2 ^ 64) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 570) 56 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 5) 88 := by
  obtain ⟨_, value⟩ := MachineHelperCallRegister.reached_write_info reach
  have source := reached_write_info_source reach
  constructor
  · right
    refine ⟨336, ?_, by decide⟩
    rw [value]
    have neg : LeanSVM.Compiler.Proofs.signExt16 (-112) = -(112 : UInt64) := by decide
    rw [neg, UInt64.add_neg_eq_sub]
    have offset : x.initStackSp - 448 + UInt64.ofNat 336 = x.initStackSp - 112 := by
      have constant : -(448 : UInt64) + UInt64.ofNat 336 = -(112 : UInt64) := by decide
      simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc] using
        congrArg (fun t : UInt64 => x.initStackSp + t) constant
    exact offset.symm
  · left
    rw [source, SourceLayout.first_account]
    have ptr : (x.ptr + 8).toNat = x.ptr.toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (by change x.ptr.toNat + 8 < 2 ^ 64; omega)
    rw [ptr]
    constructor <;> omega

end VaultV1.Proofs.MachineFirstAccountSuffix
