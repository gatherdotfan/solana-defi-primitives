import VaultV1.Proofs.MachineSyscallInventory

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaFirstPredecessor
open ArtifactMachine

def firstCall : Stmt :=
  .syscall (some 517) "sol_try_find_program_address" #[503,323,445,505,501]

def lastStore : Stmt := .storeStackImm .b8 (-328) 32

def isLast : Stmt → Bool
  | .storeStackImm sz off imm => sz == .b8 && off == (-328) && imm == 32
  | _ => false

theorem isLast_sound {s : Stmt} (h : isLast s = true) : s = lastStore := by
  cases s <;> simp [isLast] at h
  rename_i sz off imm
  obtain ⟨⟨size, rfl⟩, rfl⟩ := h
  cases sz with
  | b1 => have impossible : (SBPF.MemSize.b1 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b2 => have impossible : (SBPF.MemSize.b2 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b4 => have impossible : (SBPF.MemSize.b4 == .b8) = false := by decide
          rw [impossible] at size; cases size
  | b8 => rfl

def isFirst : Stmt → Bool
  | .syscall _ sym args => sym == "sol_try_find_program_address" &&
      args == #[503,323,445,505,501]
  | _ => false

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

/-- A kernel-checked property of the actual optimized entry blocks: the
first Squads PDA call is never a block's first statement, and its immediate
predecessor is the eight-byte write of the third seed length. -/
theorem checked :
    program.entry.blocks.toList.all (fun b =>
      (match b.stmts.toList with
       | [] => true
       | s :: _ => !isFirst s) &&
      (adjacent b.stmts.toList).all (fun (s,t) =>
        !isFirst t || isLast s)) = true := by
  decide +kernel

theorem predecessor_of_origin {s dst rest}
    (origin : MachineSyscallInventory.Origin program.entry
      (.stmts (s :: .syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest))) : s = lastStore := by
  obtain ⟨b, member, pre, equation⟩ := origin
  have blockCheck := List.all_eq_true.mp checked b member
  have pairCheck := Bool.and_eq_true_iff.mp blockCheck |>.2
  have pair := adjacent_prefix pre s
    (.syscall dst "sol_try_find_program_address" #[503,323,445,505,501]) rest
  rw [← equation] at pair
  have atPair := List.all_eq_true.mp pairCheck (s,
    .syscall dst "sol_try_find_program_address" #[503,323,445,505,501]) pair
  simp only [isFirst, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at atPair
  exact isLast_sound atPair

theorem no_first_at_head {b : Block}
    (member : b ∈ program.entry.blocks.toList)
    {dst : Option VReg} {rest : List Stmt}
    (head : b.stmts.toList =
      .syscall dst "sol_try_find_program_address" #[503,323,445,505,501] :: rest) :
    False := by
  have blockCheck := List.all_eq_true.mp checked b member
  have headCheck := (Bool.and_eq_true_iff.mp blockCheck).1
  rw [head] at headCheck
  simp [isFirst] at headCheck

def Holds (loc : Location) (ir : IRState) : Prop :=
  ∀ dst rest, loc = .stmts (.syscall dst "sol_try_find_program_address"
    #[503,323,445,505,501] :: rest) →
    loadBytes ir.mem (ir.stackPtr + signExt16 (-328)) .b8 = 32

/-- The final descriptor-length write immediately before the first Squads PDA
syscall is present in the live IR memory at every reachable call state. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds loc ir := by
  induction reach with
  | entry => intro dst rest eq; cases eq
  | @body f fc d saved bid ir env b previous found ih =>
    intro dst rest eq
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall dst "sol_try_find_program_address"
          #[503,323,445,505,501] :: rest)) ir env := by
      simpa only [eq] using (Reach.body previous found)
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have member := List.mem_of_find?_eq_some found
    have head : b.stmts.toList = .syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest := by injection eq
    exact False.elim (no_first_at_head member head)
  | @plain f fc d saved s rest ir env post previous run ih =>
    intro dst tail eq
    have seq : rest = .syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: tail := by cases eq; rfl
    subst rest
    have previousOrigin := MachineSyscallInventory.reached_origin previous
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall dst "sol_try_find_program_address"
          #[503,323,445,505,501] :: tail)) post env := by
      exact Reach.plain previous run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : s = lastStore := by
      apply predecessor_of_origin
      exact previousOrigin
    subst s
    simp only [lastStore, evalIRStmt] at run
    cases run
    simp [IRState.setMem, Proofs.loadBytes_storeBytes_b8_same,
      show signExt32 32 = (32 : UInt64) by decide]
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    intro next tail eq
    have seq : rest = .syscall next "sol_try_find_program_address"
        #[503,323,445,505,501] :: tail := by cases eq; rfl
    subst rest
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall next "sol_try_find_program_address"
          #[503,323,445,505,501] :: tail)) (retState ir dst rv mem') env' := by
      exact Reach.syscall previous run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : Stmt.syscall dst sym args = lastStore := by
      apply predecessor_of_origin
      exact MachineSyscallInventory.reached_origin previous
    cases before
  | callee => intro dst rest eq; cases eq
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    intro next tail eq
    have seq : rest = .syscall next "sol_try_find_program_address"
        #[503,323,445,505,501] :: tail := by cases eq; rfl
    subst rest
    have current : Reach program entryCert helperCerts x f fc d saved
        (.stmts (.syscall next "sol_try_find_program_address"
          #[503,323,445,505,501] :: tail)) (retState ir dst rv mem') env' := by
      exact Reach.resume previous found arity run
    have shape := MachineReach.syscall_entry current
    rcases shape with ⟨rfl, _, _, _, _⟩
    have before : Stmt.call dst name args = lastStore := by
      apply predecessor_of_origin
      exact MachineSyscallInventory.reached_origin previous
    cases before
  | jump => intro dst rest eq; cases eq

theorem reached_last_seed_length {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 328) .b8 = 32 := by
  have live := reached reach dst rest rfl
  have stack := (MachineReach.syscall_entry reach).2.2.2.2
  rw [stack] at live
  simpa only [show signExt16 (-328) = -(328 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using live

end VaultV1.Proofs.MachinePdaFirstPredecessor
