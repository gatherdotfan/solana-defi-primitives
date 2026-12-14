import VaultV1.Proofs.MachinePdaLocalRegisters

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaLocalPointerWords
open ArtifactMachine

def PointerHold (off targetOff : Int16) (known : Bool) (ir : IRState) : Prop :=
  known = true →
    loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 = ir.stackPtr + signExt16 targetOff

def stepPointer (off targetOff : Int16) (fs : List NarrowFact) (known : Bool) :
    Stmt → Bool
  | .storeStack .b8 writeOff val =>
      if writeOff == off then fs.contains (.stackBase val targetOff)
      else if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then known else false
  | .storeStackImm .b8 writeOff _ =>
      if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then known else false
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => false
  | .syscall .. | .call .. => false
  | _ => known

def scanPointer (off targetOff : Int16) (pre : List Stmt) : List NarrowFact × Bool :=
  pre.foldl (fun (fs,known) s =>
    (transferNarrowStmt fs s, stepPointer off targetOff fs known s)) ([],false)

private theorem plain_memory {s : Stmt} {ir post : IRState}
    (eligible : MachinePdaLocalLengths.plain s = true)
    (run : evalIRStmt s ir = some post) :
    post.mem = ir.mem ∧ post.stackPtr = ir.stackPtr := by
  cases s <;> simp only [MachinePdaLocalLengths.plain, Bool.false_eq_true] at eligible
  all_goals simp only [evalIRStmt] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals exact ⟨rfl,rfl⟩

theorem step_sound (off targetOff : Int16) (fs : List NarrowFact)
    (known : Bool) (s : Stmt) (ir post : IRState)
    (facts : NarrowFactsHold fs ir)
    (held : PointerHold off targetOff known ir)
    (run : evalIRStmt s ir = some post) :
    PointerHold off targetOff (stepPointer off targetOff fs known s) post := by
  cases s with
  | storeStack sz writeOff val =>
    cases sz with
    | b8 =>
      simp only [stepPointer]
      by_cases same : (writeOff == off) = true
      · have equal : writeOff = off := eq_of_beq same
        subst writeOff
        by_cases source : fs.contains (.stackBase val targetOff) = true
        · have reg := facts (.stackBase val targetOff) (List.contains_iff_mem.mp source)
          change ir.vregs val = ir.stackPtr + signExt16 targetOff at reg
          simp only [beq_self_eq_true, ite_true, PointerHold]
          simp only [evalIRStmt] at run
          cases run
          intro _
          simpa only [IRState.setMem_mem, IRState.setMem_stackPtr] using
            (loadBytes_storeBytes_b8_same ir.mem (ir.stackPtr + signExt16 off) (ir.vregs val)).trans reg
        · intro actual
          have sourceTrue : fs.contains (.stackBase val targetOff) = true := by
            simpa using actual
          exact False.elim (source sourceTrue)
      · have different : (writeOff == off) = false := by
          cases h : writeOff == off <;> simp_all
        by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
        · intro result
          have original := held (by simpa [different, disjoint] using result)
          simp only [evalIRStmt] at run
          cases run
          simpa only [IRState.setMem_mem, IRState.setMem_stackPtr] using
            (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
              (ir.vregs val) disjoint).trans original
        · simp [different, disjoint, PointerHold]
    | b1 | b2 | b4 => simp [stepPointer, PointerHold]
  | storeStackImm sz writeOff imm =>
    cases sz with
    | b8 =>
      simp only [stepPointer]
      by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
      · intro result
        have original := held (by simpa [disjoint] using result)
        simp only [evalIRStmt] at run
        cases run
        simpa only [IRState.setMem_mem, IRState.setMem_stackPtr] using
          (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
            (signExt32 imm) disjoint).trans original
      · simp [disjoint, PointerHold]
    | b1 | b2 | b4 => simp [stepPointer, PointerHold]
  | store _ _ _ _ => simp [stepPointer, PointerHold]
  | storeImm _ _ _ _ => simp [stepPointer, PointerHold]
  | syscall _ _ _ => simp [stepPointer, PointerHold]
  | call _ _ _ => simp [stepPointer, PointerHold]
  | constImm _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | constRodata _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | mov _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | binOp _ _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | binImm _ _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | neg64 _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | cmp _ _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | load _ _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | loadStack _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | stackAddr _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held
  | rodataLoad _ _ _ _ _ =>
    have same := plain_memory (by simp [MachinePdaLocalLengths.plain]) run
    simpa [stepPointer, PointerHold, same.1, same.2] using held

def Holds (off targetOff : Int16) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧
      NarrowFactsHold (scanPointer off targetOff pre).1 ir ∧
      PointerHold off targetOff (scanPointer off targetOff pre).2 ir

private theorem advance {off targetOff d s rest ir post}
    (held : Holds off targetOff d (.stmts (s :: rest)) ir)
    (effect : ∀ fs known,
      NarrowFactsHold fs ir → PointerHold off targetOff known ir →
      NarrowFactsHold (transferNarrowStmt fs s) post ∧
      PointerHold off targetOff (stepPointer off targetOff fs known s) post) :
    Holds off targetOff d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, facts, word⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [scanPointer, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scanPointer off targetOff pre).1
          (scanPointer off targetOff pre).2 facts word

theorem reached (off targetOff : Int16)
    {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds off targetOff depth loc ir := by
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
      apply Or.inr
      refine ⟨b, List.mem_of_find?_eq_some found, [], ?_, ?_⟩
      · simp
      · constructor
        · intro fact member
          simp [scanPointer] at member
        · simp [scanPointer, PointerHold]
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨transferNarrow_sound facts run, step_sound off targetOff fs known s ir post facts word run⟩)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨hostNarrow_sound facts, by simp [stepPointer, PointerHold]⟩)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨hostNarrow_sound facts, by simp [stepPointer, PointerHold]⟩)
  | jump => exact Or.inr trivial

def scanSites (off targetOff : Int16) (start : List NarrowFact × Bool) :
    List Stmt → List (Stmt × (List NarrowFact × Bool))
  | [] => []
  | s :: rest => (s,start) :: scanSites off targetOff
      (transferNarrowStmt start.1 s, stepPointer off targetOff start.1 start.2 s) rest

private theorem scanSites_prefix (off targetOff : Int16)
    (start : List NarrowFact × Bool) (pre : List Stmt) (s : Stmt) (rest : List Stmt) :
    (s, pre.foldl (fun (fs,known) t =>
      (transferNarrowStmt fs t, stepPointer off targetOff fs known t)) start) ∈
      scanSites off targetOff start (pre ++ s :: rest) := by
  induction pre generalizing start with
  | nil => exact List.mem_cons_self
  | cons h pre ih =>
    simpa only [List.cons_append, scanSites, List.foldl_cons] using
      (List.mem_cons_of_mem _
        (ih (transferNarrowStmt start.1 h,
          stepPointer off targetOff start.1 start.2 h)))

def siteCheck (sym : String) (args : Array VReg) (item : Stmt × (List NarrowFact × Bool)) : Bool :=
  match item with
  | (.syscall _ actualSym actualArgs, state) =>
      if actualSym == sym && actualArgs == args then state.2 else true
  | _ => true

noncomputable def certified (off targetOff : Int16) (sym : String) (args : Array VReg) : Bool :=
  program.entry.blocks.toList.all (fun b =>
    (scanSites off targetOff ([],false) b.stmts.toList).all (siteCheck sym args))

theorem multisig_namespace_checked :
    certified (-368) (-392) "sol_try_find_program_address" #[503,323,445,505,501] = true := by
  decide +kernel

theorem multisig_creator_checked :
    certified (-352) (-392) "sol_try_find_program_address" #[503,323,445,505,501] = true := by
  decide +kernel

theorem vault_namespace_checked :
    certified (-256) (-264) "sol_try_find_program_address" #[534,209,212,535,536] = true := by
  decide +kernel

theorem reached_site {off targetOff : Int16} {sym : String} {args : Array VReg}
    {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (check : certified off targetOff sym args = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp + signExt16 off) .b8 =
      x.initStackSp + signExt16 targetOff := by
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  have live := reached off targetOff reach
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, facts, word⟩
  · exact False.elim (impossible rfl)
  · have allBlock := List.all_eq_true.mp check b member
    have site := scanSites_prefix off targetOff ([],false) pre
      (.syscall dst sym args) rest
    rw [← equation] at site
    have atSite := List.all_eq_true.mp allBlock _ site
    have known : (scanPointer off targetOff pre).2 = true := by
      simpa only [siteCheck, beq_self_eq_true, Bool.true_and, ite_true,
        scanPointer] using atSite
    have value := word known
    rw [stackEq] at value
    exact value

theorem multisig_namespace_word {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 368) .b8 = x.initStackSp - 392 := by
  have h := reached_site multisig_namespace_checked reach
  simpa only [show signExt16 (-368) = -(368 : UInt64) by decide,
    show signExt16 (-392) = -(392 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using h

theorem multisig_creator_word {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 352) .b8 = x.initStackSp - 392 := by
  have h := reached_site multisig_creator_checked reach
  simpa only [show signExt16 (-352) = -(352 : UInt64) by decide,
    show signExt16 (-392) = -(392 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using h

theorem vault_namespace_word {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 256) .b8 = x.initStackSp - 264 := by
  have h := reached_site vault_namespace_checked reach
  simpa only [show signExt16 (-256) = -(256 : UInt64) by decide,
    show signExt16 (-264) = -(264 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using h

end VaultV1.Proofs.MachinePdaLocalPointerWords
