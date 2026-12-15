import VaultV1.Proofs.MachinePubkeyCopyExecution
import VaultV1.Proofs.MachineCpiInstructionDataLength

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramCallRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiSignerGroupCount
open ArtifactMachine MachinePdaLocalLengths

private theorem far_store (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (d : Nat) (sz : LeanSVM.SBPF.MemSize)
    (val : UInt64) (lower : 24 ≤ d) (upper : d ≤ 568)
    (width : memSizeNat sz ≤ 4) :
    loadBytes (storeBytes mem (sp - UInt64.ofNat d) sz val) (sp - 8) .b8 =
      loadBytes mem (sp - 8) .b8 := by
  apply loadBytes_eq_of_mem_agree
  intro j jBound
  change j < 8 at jBound
  apply storeBytes_eq_outside
  intro k kBound same
  have kSmall : k < d := by omega
  have lhs := MachineWriteInfoExecution.stack_byte_nat sp room 8 j (by decide) jBound
  have rhs := MachineWriteInfoExecution.stack_byte_nat sp room d k upper kSmall
  change (sp - 8 + UInt64.ofNat j).toNat = sp.toNat - 8 + j at lhs
  rw [same] at lhs
  omega

private theorem far_step_sound (ir post : IRState) (fact : Option UInt64)
    (off : Int16) (d : Nat) (sz : LeanSVM.SBPF.MemSize) (imm : Int32)
    (room : 568 ≤ ir.stackPtr.toNat) (lower : 24 ≤ d) (upper : d ≤ 568)
    (width : memSizeNat sz ≤ 4)
    (sign : signExt16 off = -(UInt64.ofNat d))
    (held : WordHold (-8) fact ir)
    (run : evalIRStmt (.storeStackImm sz off imm) ir = some post) :
    WordHold (-8) fact post := by
  cases fact with
  | none => trivial
  | some value =>
    simp only [evalIRStmt] at run
    cases run
    have same := far_store ir.stackPtr room ir.mem d sz (signExt32 imm)
      lower upper width
    have old : loadBytes ir.mem (ir.stackPtr - 8) .b8 = value := by
      simpa only [WordHold,
        show signExt16 (-8) = -(8 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using held
    simpa only [WordHold, IRState.setMem_mem, IRState.setMem_stackPtr,
      sign, show signExt16 (-8) = -(8 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using same.trans old

private theorem ret_word (ir : IRState) (dst : Option VReg) (rv : UInt64)
    (mem' : UInt64 → UInt8) (value : UInt64)
    (h : loadBytes mem' (ir.stackPtr + signExt16 (-8)) .b8 = value) :
    WordHold (-8) (some value) (retState ir dst rv mem') := by
  cases dst <;> simpa only [WordHold, retState,
    IRState.setVReg_mem, IRState.setVReg_stackPtr,
    IRState.setMem_mem, IRState.setMem_stackPtr] using h

def step (fact : Option UInt64) : Stmt → Option UInt64
  | .call _ name args =>
      if (name == "fn_3_" && args == #[570,5]) ||
          (name == "fn_4_" && args == #[565,212]) then fact else none
  | .storeStackImm .b4 off _ => if off == (-56) then fact else none
  | .storeStackImm .b1 off _ =>
      if off == (-120) || off == (-119) then fact else none
  | s => stepWord (-8) fact s

def scan (pre : List Stmt) : Option UInt64 := pre.foldl step none

def Holds (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ WordHold (-8) (scan pre) ir

private theorem advance {d s rest ir post}
    (held : Holds d (.stmts (s :: rest)) ir)
    (effect : ∀ fact, WordHold (-8) fact ir → WordHold (-8) (step fact s) post) :
    Holds d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scan pre) state

theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds depth loc ir := by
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
        by simp [scan, WordHold]⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      have spEq : ir.stackPtr = x.initStackSp := by
        rcases MachineReach.shape previous with ⟨_,_,_,_,value⟩ | ⟨_,_,depthOne,_,_,_⟩
        · exact value
        · omega
      have stackRoom : 568 ≤ ir.stackPtr.toNat := by rw [spEq]; exact room
      exact advance ih (fun (fact : Option UInt64)
          (held : WordHold (-8) fact ir) => by
        cases s <;> try { simpa [step] using
          MachinePdaLocalLengths.step_sound (-8) fact _ ir post held run }
        case storeStackImm sz stackOff imm =>
          cases sz with
          | b1 =>
            by_cases h120 : stackOff = -120
            · subst stackOff
              have keep := far_step_sound ir post fact (-120) 120 .b1 imm
                stackRoom (by decide) (by decide) (by decide) (by decide) held run
              simpa [step] using keep
            · by_cases h119 : stackOff = -119
              · subst stackOff
                have keep := far_step_sound ir post fact (-119) 119 .b1 imm
                  stackRoom (by decide) (by decide) (by decide) (by decide) held run
                simpa [step] using keep
              · simp [step, h120, h119, WordHold]
          | b4 =>
            by_cases h56 : stackOff = -56
            · subst stackOff
              have keep := far_step_sound ir post fact (-56) 56 .b4 imm
                stackRoom (by decide) (by decide) (by decide) (by decide) held run
              simpa [step] using keep
            · simp [step, h56, WordHold]
          | b2 | b8 =>
            simpa [step] using MachinePdaLocalLengths.step_sound (-8)
              fact (.storeStackImm _ stackOff imm) ir post held run
        all_goals simp [evalIRStmt] at run)
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fact held => by simp [step, stepWord, WordHold])
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fact held => by
      by_cases write : name = "fn_3_" ∧ args = #[570,5]
      · rcases write with ⟨rfl,rfl⟩
        rw [MachineWriteInfoExecution.actual_helper] at found
        cases found
        have zero := (MachineReach.shape previous)
        have dZero : d = 0 := by
          rcases zero with ⟨_,_,depthZero,_,_⟩ | ⟨_,_,helperDepth,_,_,leaf⟩
          · exact depthZero
          · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
        subst d
        have frame := MachineWriteInfoExecution.reached_group_header_preserved
          previous room fuel rv mem' env' run
        cases fact with
        | none => simp [step, WordHold]
        | some value =>
          have spEq : ir.stackPtr = x.initStackSp := by
            rcases MachineReach.shape previous with ⟨_,_,_,_,result⟩ | ⟨_,_,depthOne,_,_,_⟩
            · exact result
            · omega
          have old : loadBytes ir.mem (x.initStackSp - 8) .b8 = value := by
            simpa only [WordHold, spEq,
              show signExt16 (-8) = -(8 : UInt64) by decide,
              UInt64.add_neg_eq_sub] using held
          have current : loadBytes mem' (ir.stackPtr + signExt16 (-8)) .b8 = value := by
            rw [spEq, show signExt16 (-8) = -(8 : UInt64) by decide,
              UInt64.add_neg_eq_sub]
            exact frame.2.trans old
          have kept := ret_word ir dst rv mem' value current
          simpa only [step, beq_self_eq_true, Bool.true_and,
            Bool.true_or, Bool.or_true, ite_true] using kept
      · by_cases copy : name = "fn_4_" ∧ args = #[565,212]
        · rcases copy with ⟨rfl,rfl⟩
          rw [MachinePubkeyCopyExecution.actual_helper] at found
          cases found
          have zero := (MachineReach.shape previous)
          have dZero : d = 0 := by
            rcases zero with ⟨_,_,depthZero,_,_⟩ | ⟨_,_,helperDepth,_,_,leaf⟩
            · exact depthZero
            · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
          subst d
          have frame := MachinePubkeyCopyExecution.reached_workspace_header_preserved
            previous room fuel rv mem' env' run
          cases fact with
          | none => simp [step, WordHold]
          | some value =>
            have spEq : ir.stackPtr = x.initStackSp := by
              rcases MachineReach.shape previous with ⟨_,_,_,_,result⟩ | ⟨_,_,depthOne,_,_,_⟩
              · exact result
              · omega
            have old : loadBytes ir.mem (x.initStackSp - 8) .b8 = value := by
              simpa only [WordHold, spEq,
                show signExt16 (-8) = -(8 : UInt64) by decide,
                UInt64.add_neg_eq_sub] using held
            have current : loadBytes mem' (ir.stackPtr + signExt16 (-8)) .b8 = value := by
              rw [spEq, show signExt16 (-8) = -(8 : UInt64) by decide,
                UInt64.add_neg_eq_sub]
              exact frame.2.trans old
            have kept := ret_word ir dst rv mem' value current
            simpa only [step, beq_self_eq_true, Bool.true_and,
              Bool.true_or, Bool.or_true, ite_true] using kept
        · simp [step, write, copy, WordHold]
    )
  | jump => exact Or.inr trivial

def siteOK : List Stmt → Option UInt64 → Bool
  | [], _ => true
  | s :: rest, fact =>
      (match s with
      | .syscall _ sym args =>
          if sym == "sol_invoke_signed_c" && args == #[557,570,17,561,17]
          then fact == some 3 else true
      | _ => true) && siteOK rest (step fact s)

noncomputable def certified : Bool :=
  program.entry.blocks.toList.all (fun b => siteOK b.stmts.toList none)

theorem checked : certified = true := by decide +kernel

private theorem siteOK_prefix (pre rest : List Stmt) (fact : Option UInt64)
    (dst : Option VReg)
    (checked : siteOK
      (pre ++ .syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)
      fact = true) :
    pre.foldl step fact = some 3 := by
  induction pre generalizing fact with
  | nil =>
    have pair : fact = some 3 ∧
        siteOK rest (step fact (.syscall dst "sol_invoke_signed_c"
          #[557,570,17,561,17])) = true := by
      simpa [siteOK] using checked
    exact pair.1
  | cons s pre ih =>
    have tail : siteOK
        (pre ++ .syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)
        (step fact s) = true := by
      simp only [List.cons_append, siteOK, Bool.and_eq_true] at checked
      exact checked.2
    simpa only [List.foldl_cons] using ih (step fact s) tail

/-- Every reached native CPI passes exactly one signer group with three seed
descriptors. The word survives both actual helper executions and all intervening
stack writes. -/
theorem reached_site {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 8) .b8 = 3 := by
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  have live := reached room reach
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, held⟩
  · exact False.elim (impossible rfl)
  · have allBlock := List.all_eq_true.mp checked b member
    have atSite := siteOK_prefix pre rest none dst (by
      simpa only [certified, equation] using allBlock)
    unfold scan at held
    rw [atSite] at held
    simpa only [WordHold, stackEq,
      show signExt16 (-8) = -(8 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using held

theorem reached_any {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 8) .b8 = 3 := by
  obtain ⟨needs, req, _⟩ := MachineRegisterSites.reached_requirements reach
  change (if args == #[557,570,17,561,17] then some
    [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1),
      .stackBase 561 (-16)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[557,570,17,561,17] := eq_of_beq same
    subst args
    exact reached_site room reach
  · cases req

end VaultV1.Proofs.MachineCpiSignerGroupCount
