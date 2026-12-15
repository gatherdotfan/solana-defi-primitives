import VaultV1.Proofs.MachinePdaCrossBlockPointerWord

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaCustodyKeyWord
open ArtifactMachine

def RegWordHold (off : Int16) (target : VReg) (known : Bool) (ir : IRState) : Prop :=
  known = true → loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 = ir.vregs target

def step (off : Int16) (target : VReg) (known : Bool) : Stmt → Bool
  | .storeStack .b8 writeOff src =>
      if writeOff == off && src == target then true
      else if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then known else false
  | .storeStackImm .b8 writeOff _ =>
      if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then known else false
  | _ => false

def scan (off : Int16) (target : VReg) (pre : List Stmt) : Bool :=
  pre.foldl (step off target) false

theorem step_sound (off : Int16) (target : VReg) (known : Bool)
    (s : Stmt) (ir post : IRState)
    (held : RegWordHold off target known ir)
    (run : evalIRStmt s ir = some post) :
    RegWordHold off target (step off target known s) post := by
  cases s with
  | storeStack sz writeOff src =>
    cases sz with
    | b8 =>
      simp only [step]
      by_cases source : (writeOff == off && src == target) = true
      · have pair := Bool.and_eq_true_iff.mp source
        have offset : writeOff = off := eq_of_beq pair.1
        have register : src = target := eq_of_beq pair.2
        subst writeOff
        subst src
        simp only [beq_self_eq_true, Bool.true_and, ite_true, RegWordHold]
        simp only [evalIRStmt] at run
        cases run
        intro _
        simpa only [IRState.setMem_mem, IRState.setMem_stackPtr, IRState.setMem_vregs] using
          loadBytes_storeBytes_b8_same ir.mem (ir.stackPtr + signExt16 off) (ir.vregs target)
      · have different : (writeOff == off && src == target) = false := by
          cases h : writeOff == off && src == target <;> simp_all
        by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
        · intro result
          have original := held (by simpa [different, disjoint] using result)
          simp only [evalIRStmt] at run
          cases run
          simpa only [IRState.setMem_mem, IRState.setMem_stackPtr, IRState.setMem_vregs] using
            (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
              (ir.vregs src) disjoint).trans original
        · simp [different, disjoint, RegWordHold]
    | b1 | b2 | b4 => simp [step, RegWordHold]
  | storeStackImm sz writeOff imm =>
    cases sz with
    | b8 =>
      simp only [step]
      by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
      · intro result
        have original := held (by simpa [disjoint] using result)
        simp only [evalIRStmt] at run
        cases run
        simpa only [IRState.setMem_mem, IRState.setMem_stackPtr, IRState.setMem_vregs] using
          (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
            (signExt32 imm) disjoint).trans original
      · simp [disjoint, RegWordHold]
    | b1 | b2 | b4 => simp [step, RegWordHold]
  | constImm _ _ => simp [step, RegWordHold]
  | constRodata _ _ => simp [step, RegWordHold]
  | mov _ _ => simp [step, RegWordHold]
  | binOp _ _ _ _ => simp [step, RegWordHold]
  | binImm _ _ _ _ => simp [step, RegWordHold]
  | neg64 _ _ => simp [step, RegWordHold]
  | cmp _ _ _ _ => simp [step, RegWordHold]
  | load _ _ _ _ => simp [step, RegWordHold]
  | store _ _ _ _ => simp [step, RegWordHold]
  | storeImm _ _ _ _ => simp [step, RegWordHold]
  | loadStack _ _ _ => simp [step, RegWordHold]
  | stackAddr _ _ => simp [step, RegWordHold]
  | syscall _ _ _ => simp [step, RegWordHold]
  | call _ _ _ => simp [step, RegWordHold]
  | rodataLoad _ _ _ _ _ => simp [step, RegWordHold]

def Holds (off : Int16) (target : VReg) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ RegWordHold off target (scan off target pre) ir

private theorem advance {off target d s rest ir post}
    (held : Holds off target d (.stmts (s :: rest)) ir)
    (effect : ∀ known, RegWordHold off target known ir →
      RegWordHold off target (step off target known s) post) :
    Holds off target d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scan off target pre) state

theorem reached (off : Int16) (target : VReg)
    {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds off target depth loc ir := by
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
      exact Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp,
        by simp [scan, RegWordHold]⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun known held => step_sound off target known s ir post held run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun known held => by simp [step, RegWordHold])
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun known held => by simp [step, RegWordHold])
  | jump => exact Or.inr trivial

def scanSites (off : Int16) (target : VReg) (start : Bool) :
    List Stmt → List (Stmt × Bool)
  | [] => []
  | s :: rest => (s,start) :: scanSites off target (step off target start s) rest

private theorem scanSites_prefix (off : Int16) (target : VReg) (start : Bool)
    (pre : List Stmt) (s : Stmt) (rest : List Stmt) :
    (s, pre.foldl (step off target) start) ∈
      scanSites off target start (pre ++ s :: rest) := by
  induction pre generalizing start with
  | nil => exact List.mem_cons_self
  | cons h pre ih => exact List.mem_cons_of_mem _ (ih (step off target start h))

def siteCheck (sym : String) (args : Array VReg) (item : Stmt × Bool) : Bool :=
  match item with
  | (.syscall _ actualSym actualArgs, known) =>
      if actualSym == sym && actualArgs == args then known else true
  | _ => true

noncomputable def certified (off : Int16) (target : VReg) (sym : String)
    (args : Array VReg) : Bool :=
  program.entry.blocks.toList.all (fun b =>
    (scanSites off target false b.stmts.toList).all (siteCheck sym args))

theorem custody_key_checked :
    certified (-352) 520 "sol_try_find_program_address" #[503,258,445,505,501] = true := by
  decide +kernel

theorem reached_site {off : Int16} {target : VReg} {sym : String}
    {args : Array VReg} {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (check : certified off target sym args = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp + signExt16 off) .b8 = ir.vregs target := by
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  have live := reached off target reach
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, held⟩
  · exact False.elim (impossible rfl)
  · have allBlock := List.all_eq_true.mp check b member
    have site := scanSites_prefix off target false pre (.syscall dst sym args) rest
    rw [← equation] at site
    have atSite := List.all_eq_true.mp allBlock _ site
    have known : scan off target pre = true := by
      simpa only [siteCheck, beq_self_eq_true, Bool.true_and, ite_true,
        scan] using atSite
    have value := held known
    rw [stackEq] at value
    exact value

theorem custody_key_word {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 352) .b8 = ir.vregs 172 + 8 := by
  have word := reached_site custody_key_checked reach
  have register := MachinePdaPointerRegisters.custody_key_register reach
  rw [register] at word
  simpa only [show signExt16 (-352) = -(352 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using word

end VaultV1.Proofs.MachinePdaCustodyKeyWord
