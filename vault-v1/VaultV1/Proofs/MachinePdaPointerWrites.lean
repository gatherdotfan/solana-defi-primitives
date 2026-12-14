import VaultV1.Proofs.MachinePdaLastStores

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaPointerWrites
open ArtifactMachine MachinePdaLastStores

def headPointerCheck : List Stmt → Bool
  | .storeStackImm .b8 lenOff imm :: .syscall _ sym args :: _ =>
      match expected sym args with
      | some (off,val) => !(lenOff == off && imm == val)
      | none => true
  | _ => true

theorem checked_heads : program.entry.blocks.toList.all
    (fun b => headPointerCheck b.stmts.toList) = true := by
  decide +kernel

theorem no_pointer_site_at_head {b : Block}
    (member : b ∈ program.entry.blocks.toList)
    {dst sym args rest lenOff imm}
    (head : b.stmts.toList = .storeStackImm .b8 lenOff imm ::
      .syscall dst sym args :: rest)
    (lengthEq : expected sym args = some (lenOff,imm)) : False := by
  have check := List.all_eq_true.mp checked_heads b member
  rw [head] at check
  simp only [headPointerCheck, lengthEq, beq_self_eq_true, Bool.true_and,
    Bool.not_true, Bool.false_eq_true] at check

private theorem after_length_store_entry {x : LowerObservation.Input} {f fc depth saved ir env}
    {dst sym args rest lenOff imm}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.storeStackImm .b8 lenOff imm :: .syscall dst sym args :: rest)) ir env) :
    f = program.entry := by
  have step : evalIRStmt (.storeStackImm .b8 lenOff imm) ir =
      some (ir.setMem (storeBytes ir.mem (ir.stackPtr + signExt16 lenOff) .b8
        (signExt32 imm))) := rfl
  have after := Reach.plain reach step
  exact (MachineReach.syscall_entry after).1

def Holds (loc : Location) (ir : IRState) : Prop :=
  (∀ dst sym args rest ptrOff src lenOff imm,
    loc = .stmts (.storeStackImm .b8 lenOff imm :: .syscall dst sym args :: rest) →
    expectedPointer sym args = some (ptrOff,src) →
    expected sym args = some (lenOff,imm) →
    loadBytes ir.mem (ir.stackPtr + signExt16 ptrOff) .b8 = ir.vregs src) ∧
  (∀ dst sym args rest ptrOff src lenOff imm,
    loc = .stmts (.syscall dst sym args :: rest) →
    expectedPointer sym args = some (ptrOff,src) →
    expected sym args = some (lenOff,imm) →
    8 ≤ Int.natAbs (ptrOff.toInt - lenOff.toInt) →
    loadBytes ir.mem (ir.stackPtr + signExt16 ptrOff) .b8 = ir.vregs src)

/-- Live final pointer descriptor words at all reached PDA calls equal the
virtual registers stored just before their respective length words. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds loc ir := by
  induction reach with
  | entry => constructor <;> intro dst sym args rest ptrOff src lenOff imm eq <;> cases eq
  | @body f fc d saved bid ir env b previous found ih =>
    constructor
    · intro dst sym args rest ptrOff src lenOff imm eq pointerEq lengthEq
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.storeStackImm .b8 lenOff imm :: .syscall dst sym args :: rest)) ir env := by
        simpa only [eq] using (Reach.body previous found)
      have func := after_length_store_entry current
      subst f
      have head : b.stmts.toList = .storeStackImm .b8 lenOff imm ::
          .syscall dst sym args :: rest := by injection eq
      exact False.elim (no_pointer_site_at_head
        (List.mem_of_find?_eq_some found) head lengthEq)
    · intro dst sym args rest ptrOff src lenOff imm eq pointerEq lengthEq disj
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.syscall dst sym args :: rest)) ir env := by
        simpa only [eq] using (Reach.body previous found)
      have func := (MachineReach.syscall_entry current).1
      subst f
      have head : b.stmts.toList = .syscall dst sym args :: rest := by injection eq
      exact False.elim (no_site_at_head
        (List.mem_of_find?_eq_some found) head lengthEq)
  | @plain f fc d saved s rest ir env post previous run ih =>
    constructor
    · intro dst sym args tail ptrOff src lenOff imm eq pointerEq lengthEq
      have seq : rest = .storeStackImm .b8 lenOff imm ::
          .syscall dst sym args :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.storeStackImm .b8 lenOff imm :: .syscall dst sym args :: tail))
          post env := Reach.plain previous run
      have func := after_length_store_entry current
      subst f
      have before := pointer_predecessor_of_origin
        (MachineSyscallInventory.reached_origin previous) pointerEq lengthEq
      rw [before.1] at run
      simp only [evalIRStmt] at run
      cases run
      simp [IRState.setMem, loadBytes_storeBytes_b8_same]
    · intro dst sym args tail ptrOff src lenOff imm eq pointerEq lengthEq disj
      have seq : rest = .syscall dst sym args :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.syscall dst sym args :: tail)) post env := Reach.plain previous run
      have func := (MachineReach.syscall_entry current).1
      subst f
      have before : s = .storeStackImm .b8 lenOff imm :=
        predecessor_of_origin (MachineSyscallInventory.reached_origin previous) lengthEq
      subst s
      have prior := ih.1 dst sym args tail ptrOff src lenOff imm rfl pointerEq lengthEq
      simp only [evalIRStmt] at run
      cases run
      simpa only [IRState.setMem, IRState.setMem_vregs, IRState.setMem_stackPtr]
        using ((loadBytes_storeBytes_b8_nonOverlapping_stack
          ir.mem ir.stackPtr ptrOff lenOff (signExt32 imm) disj).trans prior)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    constructor
    · intro next nextSym nextArgs tail ptrOff src lenOff imm eq pointerEq lengthEq
      have seq : rest = .storeStackImm .b8 lenOff imm ::
          .syscall next nextSym nextArgs :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.storeStackImm .b8 lenOff imm :: .syscall next nextSym nextArgs :: tail))
          (retState ir dst rv mem') env' := Reach.syscall previous run
      have func := after_length_store_entry current
      subst f
      have before := pointer_predecessor_of_origin
        (MachineSyscallInventory.reached_origin previous) pointerEq lengthEq
      cases before.1
    · intro next nextSym nextArgs tail ptrOff src lenOff imm eq pointerEq lengthEq disj
      have seq : rest = .syscall next nextSym nextArgs :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.syscall next nextSym nextArgs :: tail))
          (retState ir dst rv mem') env' := Reach.syscall previous run
      have func := (MachineReach.syscall_entry current).1
      subst f
      have before : Stmt.syscall dst sym args = .storeStackImm .b8 lenOff imm :=
        predecessor_of_origin (MachineSyscallInventory.reached_origin previous) lengthEq
      cases before
  | callee => constructor <;> intro dst sym args rest ptrOff src lenOff imm eq <;> cases eq
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    constructor
    · intro next nextSym nextArgs tail ptrOff src lenOff imm eq pointerEq lengthEq
      have seq : rest = .storeStackImm .b8 lenOff imm ::
          .syscall next nextSym nextArgs :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.storeStackImm .b8 lenOff imm :: .syscall next nextSym nextArgs :: tail))
          (retState ir dst rv mem') env' := Reach.resume previous found arity run
      have func := after_length_store_entry current
      subst f
      have before := pointer_predecessor_of_origin
        (MachineSyscallInventory.reached_origin previous) pointerEq lengthEq
      cases before.1
    · intro next nextSym nextArgs tail ptrOff src lenOff imm eq pointerEq lengthEq disj
      have seq : rest = .syscall next nextSym nextArgs :: tail := by cases eq; rfl
      subst rest
      have current : Reach program entryCert helperCerts x f fc d saved
          (.stmts (.syscall next nextSym nextArgs :: tail))
          (retState ir dst rv mem') env' := Reach.resume previous found arity run
      have func := (MachineReach.syscall_entry current).1
      subst f
      have before : Stmt.call dst name args = .storeStackImm .b8 lenOff imm :=
        predecessor_of_origin (MachineSyscallInventory.reached_origin previous) lengthEq
      cases before
  | jump => constructor <;> intro dst sym args rest ptrOff src lenOff imm eq <;> cases eq

theorem multisig_pointer {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 336) .b8 = ir.vregs 514 := by
  have live := (reached reach).2 dst "sol_try_find_program_address"
    #[503,323,445,505,501] rest (-336) 514 (-328) 32 rfl (by decide) (by decide) (by decide)
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at live
  simpa only [show signExt16 (-336) = -(336 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using live

theorem custody_pointer {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 320) .b8 = ir.vregs 499 := by
  have live := (reached reach).2 dst "sol_try_find_program_address"
    #[503,258,445,505,501] rest (-320) 499 (-312) 1 rfl (by decide) (by decide) (by decide)
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at live
  simpa only [show signExt16 (-320) = -(320 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using live

theorem vault_pointer {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 240) .b8 = ir.vregs 530 := by
  have live := (reached reach).2 dst "sol_try_find_program_address"
    #[534,209,212,535,536] rest (-240) 530 (-232) 32 rfl (by decide) (by decide) (by decide)
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at live
  simpa only [show signExt16 (-240) = -(240 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using live

end VaultV1.Proofs.MachinePdaPointerWrites
