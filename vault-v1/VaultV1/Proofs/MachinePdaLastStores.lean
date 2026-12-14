import VaultV1.Proofs.MachineSyscallInventory

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaLastStores
open ArtifactMachine

def adjacent : List Stmt → List (Stmt × Stmt)
  | a :: b :: rest => (a,b) :: adjacent (b :: rest)
  | _ => []

theorem adjacent_prefix (pre : List Stmt) (s t : Stmt) (rest : List Stmt) :
    (s,t) ∈ adjacent (pre ++ s :: t :: rest) := by
  induction pre with
  | nil => simp [adjacent]
  | cons h pre ih =>
    cases pre with
    | nil => simp [adjacent]
    | cons h' pre =>
      simp only [List.cons_append, adjacent]
      exact List.mem_cons_of_mem _ ih

def triples : List Stmt → List (Stmt × Stmt × Stmt)
  | a :: b :: c :: rest => (a,b,c) :: triples (b :: c :: rest)
  | _ => []

private theorem triples_cons (head : Stmt) (xs : List Stmt)
    (item : Stmt × Stmt × Stmt) (present : item ∈ triples xs) :
    item ∈ triples (head :: xs) := by
  cases xs with
  | nil => simp [triples] at present
  | cons a xs =>
    cases xs with
    | nil => simp [triples] at present
    | cons b rest =>
      simp only [triples]
      exact List.mem_cons_of_mem _ present

theorem triples_prefix (pre : List Stmt) (a b c : Stmt) (rest : List Stmt) :
    (a,b,c) ∈ triples (pre ++ a :: b :: c :: rest) := by
  induction pre with
  | nil => simp [triples]
  | cons h pre ih =>
    simpa only [List.cons_append] using
      triples_cons h (pre ++ a :: b :: c :: rest) (a,b,c) ih

def expected (sym : String) (args : Array VReg) : Option (Int16 × Int32) :=
  if sym == "sol_try_find_program_address" then
    if args == #[503,323,445,505,501] then some (-328,32)
    else if args == #[503,258,445,505,501] then some (-312,1)
    else if args == #[534,209,212,535,536] then some (-232,32)
    else none
  else none

def expectedPointer (sym : String) (args : Array VReg) : Option (Int16 × VReg) :=
  if sym == "sol_try_find_program_address" then
    if args == #[503,323,445,505,501] then some (-336,514)
    else if args == #[503,258,445,505,501] then some (-320,499)
    else if args == #[534,209,212,535,536] then some (-240,530)
    else none
  else none

def isStore (s : Stmt) (off : Int16) (imm : Int32) : Bool :=
  match s with
  | .storeStackImm sz actualOff actualImm =>
      sz == .b8 && actualOff == off && actualImm == imm
  | _ => false

theorem isStore_sound {s : Stmt} {off : Int16} {imm : Int32}
    (h : isStore s off imm = true) : s = .storeStackImm .b8 off imm := by
  cases s <;> simp [isStore] at h
  rename_i sz actualOff actualImm
  obtain ⟨⟨size, rfl⟩, rfl⟩ := h
  cases sz with
  | b1 => have impossible : (SBPF.MemSize.b1 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b2 => have impossible : (SBPF.MemSize.b2 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b4 => have impossible : (SBPF.MemSize.b4 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b8 => rfl

def isStoreReg (s : Stmt) (off : Int16) (src : VReg) : Bool :=
  match s with
  | .storeStack sz actualOff actualSrc =>
      sz == .b8 && actualOff == off && actualSrc == src
  | _ => false

theorem isStoreReg_sound {s : Stmt} {off : Int16} {src : VReg}
    (h : isStoreReg s off src = true) : s = .storeStack .b8 off src := by
  cases s <;> simp [isStoreReg] at h
  rename_i sz actualOff actualSrc
  obtain ⟨⟨size, rfl⟩, rfl⟩ := h
  cases sz with
  | b1 => have impossible : (SBPF.MemSize.b1 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b2 => have impossible : (SBPF.MemSize.b2 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b4 => have impossible : (SBPF.MemSize.b4 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b8 => rfl

def tripleCheck (a b c : Stmt) : Bool :=
  match c with
  | .syscall _ sym args =>
      match expectedPointer sym args, expected sym args with
      | some (ptrOff,src), some (lenOff,imm) =>
          isStoreReg a ptrOff src && isStore b lenOff imm
      | _, _ => true
  | _ => true

/-- The two last statements before each PDA syscall write its final pointer
and length descriptor words. This checks all actual optimized blocks. -/
theorem checked_pointer : program.entry.blocks.toList.all (fun block =>
    (triples block.stmts.toList).all (fun (a,b,c) => tripleCheck a b c)) = true := by
  decide +kernel

theorem pointer_predecessor_of_origin {a b dst sym args rest ptrOff src lenOff imm}
    (origin : MachineSyscallInventory.Origin program.entry
      (.stmts (a :: b :: .syscall dst sym args :: rest)))
    (pointerEq : expectedPointer sym args = some (ptrOff,src))
    (lengthEq : expected sym args = some (lenOff,imm)) :
    a = .storeStack .b8 ptrOff src ∧
    b = .storeStackImm .b8 lenOff imm := by
  obtain ⟨block, member, pre, equation⟩ := origin
  have all := List.all_eq_true.mp checked_pointer block member
  have triple := triples_prefix pre a b (.syscall dst sym args) rest
  rw [← equation] at triple
  have atTriple := List.all_eq_true.mp all (a,b,.syscall dst sym args) triple
  simp only [tripleCheck, pointerEq, lengthEq, Bool.and_eq_true] at atTriple
  exact ⟨isStoreReg_sound atTriple.1, isStore_sound atTriple.2⟩

def headCheck : List Stmt → Bool
  | .syscall _ sym args :: _ => (expected sym args).isNone
  | _ => true

def pairCheck (s t : Stmt) : Bool :=
  match t with
  | .syscall _ sym args =>
      match expected sym args with
      | some (off,imm) => isStore s off imm
      | none => true
  | _ => true

/-- All three actual PDA syscalls have a last descriptor-length store in the
same optimized block, with no block entry directly at the syscall. -/
theorem checked : program.entry.blocks.toList.all (fun b =>
    headCheck b.stmts.toList &&
    (adjacent b.stmts.toList).all
      (fun (s,t) => pairCheck s t)) = true := by
  decide +kernel

theorem predecessor_of_origin {s dst sym args rest off imm}
    (origin : MachineSyscallInventory.Origin program.entry
      (.stmts (s :: .syscall dst sym args :: rest)))
    (expectedEq : expected sym args = some (off,imm)) :
    s = .storeStackImm .b8 off imm := by
  obtain ⟨b, member, pre, equation⟩ := origin
  have pairCheckAll := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked b member)).2
  have pair := adjacent_prefix pre s
    (.syscall dst sym args) rest
  rw [← equation] at pair
  have atPair := List.all_eq_true.mp pairCheckAll (s, .syscall dst sym args) pair
  simp only [pairCheck, expectedEq] at atPair
  exact isStore_sound atPair

theorem no_site_at_head {b : Block}
    (member : b ∈ program.entry.blocks.toList)
    {dst sym args rest off imm}
    (head : b.stmts.toList = .syscall dst sym args :: rest)
    (expectedEq : expected sym args = some (off,imm)) : False := by
  have blockCheck := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked b member)).1
  rw [head] at blockCheck
  simp only [headCheck, expectedEq, Option.isNone_some, Bool.false_eq_true] at blockCheck

def Holds (loc : Location) (ir : IRState) : Prop :=
  ∀ dst sym args rest off imm,
    loc = .stmts (.syscall dst sym args :: rest) →
    expected sym args = some (off,imm) →
    loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 = signExt32 imm

theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds loc ir := by
  induction reach with
  | entry => intro dst sym args rest off imm eq _; cases eq
  | @body f fc d saved bid ir env b previous found ih =>
    intro dst sym args rest off imm eq expectedEq
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall dst sym args :: rest)) ir env := by
      simpa only [eq] using (Reach.body previous found)
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have head : b.stmts.toList = .syscall dst sym args :: rest := by injection eq
    exact False.elim (no_site_at_head (List.mem_of_find?_eq_some found) head expectedEq)
  | @plain f fc d saved s rest ir env post previous run ih =>
    intro dst sym args tail off imm eq expectedEq
    have seq : rest = .syscall dst sym args :: tail := by cases eq; rfl
    subst rest
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall dst sym args :: tail)) post env := Reach.plain previous run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : s = .storeStackImm .b8 off imm :=
      predecessor_of_origin (MachineSyscallInventory.reached_origin previous) expectedEq
    subst s
    simp only [evalIRStmt] at run
    cases run
    simp [IRState.setMem, loadBytes_storeBytes_b8_same]
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    intro next nextSym nextArgs tail off imm eq expectedEq
    have seq : rest = .syscall next nextSym nextArgs :: tail := by cases eq; rfl
    subst rest
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall next nextSym nextArgs :: tail))
        (retState ir dst rv mem') env' := Reach.syscall previous run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : Stmt.syscall dst sym args = .storeStackImm .b8 off imm :=
      predecessor_of_origin (MachineSyscallInventory.reached_origin previous) expectedEq
    cases before
  | callee => intro dst sym args rest off imm eq _; cases eq
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    intro next nextSym nextArgs tail off imm eq expectedEq
    have seq : rest = .syscall next nextSym nextArgs :: tail := by cases eq; rfl
    subst rest
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall next nextSym nextArgs :: tail))
        (retState ir dst rv mem') env' := Reach.resume previous found arity run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : Stmt.call dst name args = .storeStackImm .b8 off imm :=
      predecessor_of_origin (MachineSyscallInventory.reached_origin previous) expectedEq
    cases before
  | jump => intro dst sym args rest off imm eq _; cases eq

/-- Exact live final descriptor length at each of the three reached PDA sites. -/
theorem reached_last_length {x : LowerObservation.Input} {f fc depth saved ir env dst sym args rest off imm}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env)
    (expectedEq : expected sym args = some (off,imm)) :
    loadBytes ir.mem (x.initStackSp + signExt16 off) .b8 = signExt32 imm := by
  have live := reached reach dst sym args rest off imm rfl expectedEq
  rw [(MachineReach.syscall_entry reach).2.2.2.2] at live
  exact live

theorem multisig_length {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 328) .b8 = 32 := by
  have h := reached_last_length reach (off := -328) (imm := 32) (by decide)
  simpa only [show signExt16 (-328) = -(328 : UInt64) by decide,
    show signExt32 32 = (32 : UInt64) by decide, UInt64.add_neg_eq_sub] using h

theorem custody_length {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 312) .b8 = 1 := by
  have h := reached_last_length reach (off := -312) (imm := 1) (by decide)
  simpa only [show signExt16 (-312) = -(312 : UInt64) by decide,
    show signExt32 1 = (1 : UInt64) by decide, UInt64.add_neg_eq_sub] using h

theorem vault_length {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 232) .b8 = 32 := by
  have h := reached_last_length reach (off := -232) (imm := 32) (by decide)
  simpa only [show signExt16 (-232) = -(232 : UInt64) by decide,
    show signExt32 32 = (32 : UInt64) by decide, UInt64.add_neg_eq_sub] using h

end VaultV1.Proofs.MachinePdaLastStores
