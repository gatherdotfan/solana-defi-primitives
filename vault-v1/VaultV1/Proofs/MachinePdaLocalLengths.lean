import VaultV1.Proofs.MachinePdaDescriptorCarry

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaLocalLengths
open ArtifactMachine

def WordHold (off : Int16) (fact : Option UInt64) (ir : IRState) : Prop :=
  match fact with
  | none => True
  | some value => loadBytes ir.mem (ir.stackPtr + signExt16 off) .b8 = value

def stepWord (off : Int16) (fact : Option UInt64) : Stmt → Option UInt64
  | .storeStackImm .b8 writeOff imm =>
      if writeOff == off then some (signExt32 imm)
      else if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then fact else none
  | .storeStack .b8 writeOff _ =>
      if decide (8 ≤ Int.natAbs (off.toInt - writeOff.toInt)) then fact else none
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => none
  | .syscall .. | .call .. => none
  | _ => fact

def scanWord (off : Int16) (pre : List Stmt) : Option UInt64 :=
  pre.foldl (stepWord off) none

def plain : Stmt → Bool
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => false
  | .syscall .. | .call .. => false
  | _ => true

private theorem plain_memory {s : Stmt} {ir post : IRState}
    (eligible : plain s = true) (run : evalIRStmt s ir = some post) :
    post.mem = ir.mem ∧ post.stackPtr = ir.stackPtr := by
  cases s <;> simp only [plain, Bool.false_eq_true] at eligible
  all_goals simp only [evalIRStmt] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals exact ⟨rfl,rfl⟩

theorem step_sound (off : Int16) (fact : Option UInt64) (s : Stmt)
    (ir post : IRState) (held : WordHold off fact ir)
    (run : evalIRStmt s ir = some post) :
    WordHold off (stepWord off fact s) post := by
  cases s with
  | storeStackImm sz writeOff imm =>
    cases sz with
    | b8 =>
      simp only [stepWord]
      by_cases same : (writeOff == off) = true
      · have equal : writeOff = off := eq_of_beq same
        subst writeOff
        simp only [beq_self_eq_true, ite_true, WordHold]
        simp only [evalIRStmt] at run
        cases run
        exact loadBytes_storeBytes_b8_same _ _ _
      · have different : (writeOff == off) = false := by
          cases h : writeOff == off <;> simp_all
        by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
        · cases fact with
          | none => simp [different, disjoint, WordHold]
          | some value =>
            simp only [WordHold] at held
            simp only [evalIRStmt] at run
            cases run
            simpa [different, disjoint, WordHold] using
              (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
                (signExt32 imm) disjoint).trans held
        · simp [different, disjoint, WordHold]
    | b1 | b2 | b4 => simp [stepWord, WordHold]
  | storeStack sz writeOff val =>
    cases sz with
    | b8 =>
      simp only [stepWord]
      by_cases disjoint : 8 ≤ Int.natAbs (off.toInt - writeOff.toInt)
      · cases fact with
        | none => simp [disjoint, WordHold]
        | some value =>
          simp only [WordHold] at held
          simp only [evalIRStmt] at run
          cases run
          simpa [disjoint, WordHold] using
            (loadBytes_storeBytes_b8_nonOverlapping_stack _ _ off writeOff
              (ir.vregs val) disjoint).trans held
      · simp [disjoint, WordHold]
    | b1 | b2 | b4 => simp [stepWord, WordHold]
  | store _ _ _ _ => simp [stepWord, WordHold]
  | storeImm _ _ _ _ => simp [stepWord, WordHold]
  | syscall _ _ _ => simp [stepWord, WordHold]
  | call _ _ _ => simp [stepWord, WordHold]
  | constImm _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | constRodata _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | mov _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | binOp _ _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | binImm _ _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | neg64 _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | cmp _ _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | load _ _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | loadStack _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | stackAddr _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held
  | rodataLoad _ _ _ _ _ =>
    have same := plain_memory (by simp [plain]) run
    cases fact with
    | none => trivial
    | some value => simpa [WordHold, stepWord, same.1, same.2] using held

def Holds (off : Int16) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ WordHold off (scanWord off pre) ir

private theorem advance {off d s rest ir post}
    (held : Holds off d (.stmts (s :: rest)) ir)
    (effect : ∀ fact, WordHold off fact ir → WordHold off (stepWord off fact s) post) :
    Holds off d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [scanWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scanWord off pre) state

theorem reached (off : Int16) {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds off depth loc ir := by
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
        by simp [scanWord, WordHold]⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun fact held => step_sound off fact s ir post held run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fact held => by simp [stepWord, WordHold])
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fact held => by simp [stepWord, WordHold])
  | jump => exact Or.inr trivial

def siteOK (off : Int16) (sym : String) (args : Array VReg) (value : UInt64) :
    List Stmt → Option UInt64 → Bool
  | [], _ => true
  | s :: rest, fact =>
      (match s with
      | .syscall _ actualSym actualArgs =>
          if actualSym == sym && actualArgs == args then fact == some value else true
      | _ => true) && siteOK off sym args value rest (stepWord off fact s)

private theorem siteOK_prefix (off : Int16) (sym : String) (args : Array VReg)
    (value : UInt64) (pre rest : List Stmt) (fact : Option UInt64) (dst : Option VReg)
    (checked : siteOK off sym args value
      (pre ++ .syscall dst sym args :: rest) fact = true) :
    pre.foldl (stepWord off) fact = some value := by
  induction pre generalizing fact with
  | nil =>
    have pair : fact = some value ∧
        siteOK off sym args value rest (stepWord off fact (.syscall dst sym args)) = true := by
      simpa [siteOK] using checked
    exact pair.1
  | cons s pre ih =>
    have tail : siteOK off sym args value
      (pre ++ .syscall dst sym args :: rest) (stepWord off fact s) = true := by
      simp only [List.cons_append, siteOK, Bool.and_eq_true] at checked
      exact checked.2
    simpa only [List.foldl_cons] using ih (stepWord off fact s) tail

noncomputable def certified (off : Int16) (sym : String) (args : Array VReg) (value : UInt64) : Bool :=
  program.entry.blocks.toList.all (fun b => siteOK off sym args value b.stmts.toList none)

theorem reached_site {off : Int16} {sym : String} {args : Array VReg} {value : UInt64}
    {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (checked : certified off sym args value = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp + signExt16 off) .b8 = value := by
  have live := reached off reach
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, held⟩
  · exact False.elim (impossible rfl)
  · have all := List.all_eq_true.mp checked b member
    have atSite := siteOK_prefix off sym args value pre rest none dst (by
      simpa only [certified, equation] using all)
    unfold scanWord at held
    rw [atSite] at held
    simpa only [WordHold, stackEq] using held

theorem multisig_namespace_length :
    certified (-360) "sol_try_find_program_address" #[503,323,445,505,501] 8 = true := by
  decide +kernel

theorem multisig_creator_length :
    certified (-344) "sol_try_find_program_address" #[503,323,445,505,501] 8 = true := by
  decide +kernel

theorem vault_namespace_length :
    certified (-248) "sol_try_find_program_address" #[534,209,212,535,536] 8 = true := by
  decide +kernel

theorem custody_multisig_key_length :
    certified (-344) "sol_try_find_program_address" #[503,258,445,505,501] 32 = true := by
  decide +kernel

theorem custody_seed_prefix_length :
    certified (-328) "sol_try_find_program_address" #[503,258,445,505,501] 5 = true := by
  decide +kernel

theorem custody_index_length :
    certified (-312) "sol_try_find_program_address" #[503,258,445,505,501] 1 = true := by
  decide +kernel

end VaultV1.Proofs.MachinePdaLocalLengths
