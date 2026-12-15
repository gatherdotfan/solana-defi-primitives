import VaultV1.Proofs.MachinePdaPointerWrites
import VaultV1.Proofs.MachineRegisterSites
import VaultV1.Proofs.MachineScalarSites
import VaultV1.Proofs.MachineSlotReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaPointerRegisters
open ArtifactMachine MachineRegisterSites MachineRegisterTable MachineRegisterCertificate
open MachineRegisterFacts

def slotRequired : Stmt → List VReg
  | .syscall _ "sol_try_find_program_address" args =>
      if args == #[503,323,445,505,501] then [172]
      else if args == #[503,258,445,505,501] then [172]
      else if args == #[534,209,212,535,536] then [171]
      else []
  | _ => []

theorem checked_slots : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => (slotRequired s).all
      (fun r => (MachineSlotCertificate.facts b.id).contains r))) = true := by
  decide +kernel

private theorem slot_at_site {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt} {r : VReg}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (selected : r ∈ slotRequired (.syscall dst "sol_try_find_program_address" args)) :
    MachineSlotSeeds.Known x specs ir r := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  rcases MachineSlotReach.reached layout reach with impossible |
    ⟨b,member,pre,equation,known⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.syscall dst "sol_try_find_program_address" args ∈
        b.stmts.toList := by rw [equation]; simp
    have allBlock := List.all_eq_true.mp checked_slots b member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    exact known r (List.contains_iff_mem.mp
      (List.all_eq_true.mp allStmt r selected))

theorem multisig_slot {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    MachineSlotSeeds.Known x specs ir 172 :=
  slot_at_site layout reach (by simp [slotRequired])

theorem custody_slot {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    MachineSlotSeeds.Known x specs ir 172 :=
  slot_at_site layout reach (by simp [slotRequired])

theorem vault_slot {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    MachineSlotSeeds.Known x specs ir 171 :=
  slot_at_site layout reach (by simp [slotRequired])

def custodyCheck (s : Stmt) (facts : List NarrowFact) : Bool :=
  match s with
  | .syscall _ "sol_try_find_program_address" args =>
      if args == #[503,258,445,505,501] then
        facts.contains (.stackBase 499 (-376)) &&
        facts.contains (.stackBase 497 (-384))
      else true
  | _ => true

private theorem scan_prefix (fs : List NarrowFact) (pre : List Stmt)
    (s : Stmt) (rest : List Stmt) :
    (s, blockTransfer fs pre) ∈ scan fs (pre ++ s :: rest) := by
  induction pre generalizing fs with
  | nil => exact List.mem_cons_self
  | cons head pre ih => exact List.mem_cons_of_mem _ (ih (transfer fs head))

theorem checked : program.entry.blocks.toList.all (fun b =>
    (scan (atBlock table b.id) b.stmts.toList).all
      (fun (s, facts) => custodyCheck s facts)) = true := by
  decide +kernel

theorem custody_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    ir.vregs 499 = x.initStackSp - 376 := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  have invariant := MachineRegisterCertificate.reached MachineRegisterTable.checked reach
  rcases invariant with nonzero | ⟨b, member, pre, equation, sound⟩
  · exact False.elim (nonzero zero)
  · have atSite := scan_prefix (atBlock table b.id) pre
      (.syscall dst "sol_try_find_program_address" #[503,258,445,505,501]) rest
    rw [← equation] at atSite
    have checkBlock := List.all_eq_true.mp checked b member
    have checkSite := List.all_eq_true.mp checkBlock _ atSite
    have pair : (blockTransfer (atBlock table b.id) pre).contains
        (.stackBase 499 (-376)) = true ∧
        (blockTransfer (atBlock table b.id) pre).contains
        (.stackBase 497 (-384)) = true := by
      simpa [custodyCheck] using checkSite
    have fact := sound (.stackBase 499 (-376)) (List.contains_iff_mem.mp pair.1)
    change ir.vregs 499 = ir.stackPtr + signExt16 (-376) at fact
    rw [(MachineReach.syscall_entry reach).2.2.2.2] at fact
    simpa only [show signExt16 (-376) = -(376 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using fact

theorem custody_prefix_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    ir.vregs 497 = x.initStackSp - 384 := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  have invariant := MachineRegisterCertificate.reached MachineRegisterTable.checked reach
  rcases invariant with nonzero | ⟨b, member, pre, equation, sound⟩
  · exact False.elim (nonzero zero)
  · have atSite := scan_prefix (atBlock table b.id) pre
      (.syscall dst "sol_try_find_program_address" #[503,258,445,505,501]) rest
    rw [← equation] at atSite
    have checkBlock := List.all_eq_true.mp checked b member
    have checkSite := List.all_eq_true.mp checkBlock _ atSite
    have pair : (blockTransfer (atBlock table b.id) pre).contains
        (.stackBase 499 (-376)) = true ∧
        (blockTransfer (atBlock table b.id) pre).contains
        (.stackBase 497 (-384)) = true := by
      simpa [custodyCheck] using checkSite
    have fact := sound (.stackBase 497 (-384)) (List.contains_iff_mem.mp pair.2)
    change ir.vregs 497 = ir.stackPtr + signExt16 (-384) at fact
    rw [(MachineReach.syscall_entry reach).2.2.2.2] at fact
    simpa only [show signExt16 (-384) = -(384 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using fact

theorem multisig_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    ir.vregs 514 = ir.vregs 172 + 96 := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  have fact := MachineScalarSites.reached reach
    (.imm 514 .add64 172 96) (by simp [MachineScalarSites.required])
  change ir.vregs 514 = ir.vregs 172 + 96 at fact
  exact fact

theorem custody_key_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    ir.vregs 520 = ir.vregs 172 + 8 := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  have fact := MachineScalarSites.reached reach
    (.imm 520 .add64 172 8) (by simp [MachineScalarSites.required])
  change ir.vregs 520 = ir.vregs 172 + 8 at fact
  exact fact

theorem vault_register {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    ir.vregs 530 = ir.vregs 171 + 8 := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  have fact := MachineScalarSites.reached reach
    (.imm 530 .add64 171 8) (by simp [MachineScalarSites.required])
  change ir.vregs 530 = ir.vregs 171 + 8 at fact
  exact fact

end VaultV1.Proofs.MachinePdaPointerRegisters
