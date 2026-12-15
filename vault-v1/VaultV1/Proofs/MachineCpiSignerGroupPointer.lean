import VaultV1.Proofs.MachineCpiSignerGroupCount
import VaultV1.Proofs.MachinePdaCrossBlockPointerWord

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramCallRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerNarrowMask LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiSignerGroupPointer
set_option maxRecDepth 1024
open ArtifactMachine MachinePdaLocalPointerWords
open MachineRegisterTable MachineRegisterCertificate

private theorem far_store (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (d : Nat) (sz : LeanSVM.SBPF.MemSize)
    (val : UInt64) (lower : 24 ≤ d) (upper : d ≤ 568)
    (width : memSizeNat sz ≤ 4) :
    loadBytes (storeBytes mem (sp - UInt64.ofNat d) sz val) (sp - 16) .b8 =
      loadBytes mem (sp - 16) .b8 := by
  apply loadBytes_eq_of_mem_agree
  intro j jBound
  change j < 8 at jBound
  apply storeBytes_eq_outside
  intro k kBound same
  have kSmall : k < d := by omega
  have lhs := MachineWriteInfoExecution.stack_byte_nat sp room 16 j (by decide) (by omega)
  have rhs := MachineWriteInfoExecution.stack_byte_nat sp room d k upper kSmall
  change (sp - 16 + UInt64.ofNat j).toNat = sp.toNat - 16 + j at lhs
  rw [same] at lhs
  omega

private theorem far_step_sound (ir post : IRState)
    (known : Bool) (off : Int16) (d : Nat)
    (sz : LeanSVM.SBPF.MemSize) (imm : Int32)
    (room : 568 ≤ ir.stackPtr.toNat) (lower : 24 ≤ d) (upper : d ≤ 568)
    (width : memSizeNat sz ≤ 4)
    (sign : signExt16 off = -(UInt64.ofNat d))
    (held : PointerHold (-16) (-256) known ir)
    (run : evalIRStmt (.storeStackImm sz off imm) ir = some post) :
    PointerHold (-16) (-256) known post := by
  cases known with
  | false => simp [PointerHold]
  | true =>
    simp only [evalIRStmt] at run
    cases run
    have same := far_store ir.stackPtr room ir.mem d sz (signExt32 imm)
      lower upper width
    have old : loadBytes ir.mem (ir.stackPtr - 16) .b8 =
        ir.stackPtr - 256 := by
      simpa only [PointerHold,
        show signExt16 (-16) = -(16 : UInt64) by decide,
        show signExt16 (-256) = -(256 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using held rfl
    intro _
    simpa only [IRState.setMem_mem, IRState.setMem_stackPtr,
      sign, show signExt16 (-16) = -(16 : UInt64) by decide,
      show signExt16 (-256) = -(256 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using same.trans old

private theorem ret_word (ir : IRState) (dst : Option VReg) (rv : UInt64)
    (mem' : UInt64 → UInt8)
    (h : loadBytes mem' (ir.stackPtr + signExt16 (-16)) .b8 =
      ir.stackPtr + signExt16 (-256)) :
    PointerHold (-16) (-256) true (retState ir dst rv mem') := by
  cases dst <;> simpa only [PointerHold, retState,
    IRState.setVReg_mem, IRState.setVReg_stackPtr,
    IRState.setMem_mem, IRState.setMem_stackPtr] using fun _ => h

def step (fs : List NarrowFact) (known : Bool) : Stmt → Bool
  | .call _ name args =>
      if (name == "fn_3_" && args == #[570,5]) ||
          (name == "fn_4_" && args == #[565,212]) then known else false
  | .storeStackImm .b4 off _ => if off == (-56) then known else false
  | .storeStackImm .b1 off _ =>
      if off == (-120) || off == (-119) then known else false
  | s => stepPointer (-16) (-256) fs known s

def scanFrom (start : List NarrowFact × Bool) (pre : List Stmt) :
    List NarrowFact × Bool :=
  pre.foldl (fun (fs,known) s =>
    (transferNarrowStmt fs s, step fs known s)) start

def Holds (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧
      NarrowFactsHold (scanFrom (atBlock table b.id,false) pre).1 ir ∧
      PointerHold (-16) (-256) (scanFrom (atBlock table b.id,false) pre).2 ir

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem advance {d s rest ir post}
    (held : Holds d (.stmts (s :: rest)) ir)
    (effect : ∀ fs known, NarrowFactsHold fs ir →
      PointerHold (-16) (-256) known ir →
      NarrowFactsHold (transferNarrowStmt fs s) post ∧
      PointerHold (-16) (-256) (step fs known s) post) :
    Holds d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, facts, word⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [scanFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scanFrom (atBlock table b.id,false) pre).1
          (scanFrom (atBlock table b.id,false) pre).2 facts word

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
        rcases MachineReach.shape previous with ⟨func,_,_,_,_⟩ | ⟨_,_,helperDepth,_,_,_⟩
        · exact func
        · omega
      subst f
      have base := MachineRegisterCertificate.reached MachineRegisterTable.checked previous
      rcases base with nonzero | sound
      · exact False.elim (nonzero rfl)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        constructor
        · simpa only [scanFrom, List.foldl_nil, found_id found] using sound
        · simp [scanFrom, PointerHold]
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      have spEq : ir.stackPtr = x.initStackSp := by
        rcases MachineReach.shape previous with ⟨_,_,_,_,value⟩ | ⟨_,_,depthOne,_,_,_⟩
        · exact value
        · omega
      have stackRoom : 568 ≤ ir.stackPtr.toNat := by rw [spEq]; exact room
      exact advance ih (fun (fs : List NarrowFact) (known : Bool)
          (facts : NarrowFactsHold fs ir)
          (word : PointerHold (-16) (-256) known ir) => by
        constructor
        · exact transferNarrow_sound facts run
        · cases s <;> try { simpa [step] using
            (MachinePdaLocalPointerWords.step_sound (-16) (-256)
              fs known _ ir post facts word run) }
          case storeStackImm sz stackOff imm =>
            cases sz with
            | b1 =>
              by_cases h120 : stackOff = -120
              · subst stackOff
                have keep := far_step_sound ir post known (-120) 120 .b1 imm
                  stackRoom (by decide) (by decide) (by decide) (by decide) word run
                simpa [step] using keep
              · by_cases h119 : stackOff = -119
                · subst stackOff
                  have keep := far_step_sound ir post known (-119) 119 .b1 imm
                    stackRoom (by decide) (by decide) (by decide) (by decide) word run
                  simpa [step] using keep
                · simp [step, h120, h119, PointerHold]
            | b4 =>
              by_cases h56 : stackOff = -56
              · subst stackOff
                have keep := far_step_sound ir post known (-56) 56 .b4 imm
                  stackRoom (by decide) (by decide) (by decide) (by decide) word run
                simpa [step] using keep
              · simp [step, h56, PointerHold]
            | b2 | b8 =>
              simpa [step] using MachinePdaLocalPointerWords.step_sound (-16) (-256)
                fs known (.storeStackImm _ stackOff imm) ir post facts word run
          all_goals simp [evalIRStmt] at run)
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨hostNarrow_sound facts, by simp [step, stepPointer, PointerHold]⟩)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fs known facts word => by
      constructor
      · exact hostNarrow_sound facts
      · by_cases write : name = "fn_3_" ∧ args = #[570,5]
        · rcases write with ⟨rfl,rfl⟩
          rw [MachineWriteInfoExecution.actual_helper] at found
          cases found
          have dZero : d = 0 := by
            rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
              ⟨_,_,helperDepth,_,_,leaf⟩
            · exact depthZero
            · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
          subst d
          have frame := MachineWriteInfoExecution.reached_group_header_preserved
            previous room fuel rv mem' env' run
          by_cases knownTrue : known = true
          · have old := word knownTrue
            have spEq : ir.stackPtr = x.initStackSp := by
              rcases MachineReach.shape previous with ⟨_,_,_,_,value⟩ | ⟨_,_,depthOne,_,_,_⟩
              · exact value
              · omega
            have oldEq : loadBytes ir.mem (x.initStackSp - 16) .b8 =
                x.initStackSp - 256 := by
              simpa only [spEq,
                show signExt16 (-16) = -(16 : UInt64) by decide,
                show signExt16 (-256) = -(256 : UInt64) by decide,
                UInt64.add_neg_eq_sub] using old
            have current : loadBytes mem' (ir.stackPtr + signExt16 (-16)) .b8 =
                ir.stackPtr + signExt16 (-256) := by
              have composed := frame.1.trans oldEq
              simpa only [spEq,
                show signExt16 (-16) = -(16 : UInt64) by decide,
                show signExt16 (-256) = -(256 : UInt64) by decide,
                UInt64.add_neg_eq_sub] using composed
            have kept := ret_word ir dst rv mem' current
            simpa only [step, beq_self_eq_true, Bool.true_and,
              Bool.true_or, Bool.or_true, ite_true, knownTrue] using kept
          · simp [step, knownTrue, PointerHold]
        · by_cases copy : name = "fn_4_" ∧ args = #[565,212]
          · rcases copy with ⟨rfl,rfl⟩
            rw [MachinePubkeyCopyExecution.actual_helper] at found
            cases found
            have dZero : d = 0 := by
              rcases MachineReach.shape previous with ⟨_,_,depthZero,_,_⟩ |
                ⟨_,_,helperDepth,_,_,leaf⟩
              · exact depthZero
              · simp [MachineReach.leafLocation, ArtifactMachine.leafStatement] at leaf
            subst d
            have frame := MachinePubkeyCopyExecution.reached_workspace_header_preserved
              previous room fuel rv mem' env' run
            by_cases knownTrue : known = true
            · have old := word knownTrue
              have spEq : ir.stackPtr = x.initStackSp := by
                rcases MachineReach.shape previous with ⟨_,_,_,_,value⟩ | ⟨_,_,depthOne,_,_,_⟩
                · exact value
                · omega
              have oldEq : loadBytes ir.mem (x.initStackSp - 16) .b8 =
                  x.initStackSp - 256 := by
                simpa only [spEq,
                  show signExt16 (-16) = -(16 : UInt64) by decide,
                  show signExt16 (-256) = -(256 : UInt64) by decide,
                  UInt64.add_neg_eq_sub] using old
              have current : loadBytes mem' (ir.stackPtr + signExt16 (-16)) .b8 =
                  ir.stackPtr + signExt16 (-256) := by
                have composed := frame.1.trans oldEq
                simpa only [spEq,
                  show signExt16 (-16) = -(16 : UInt64) by decide,
                  show signExt16 (-256) = -(256 : UInt64) by decide,
                  UInt64.add_neg_eq_sub] using composed
              have kept := ret_word ir dst rv mem' current
              simpa only [step, beq_self_eq_true, Bool.true_and,
                Bool.true_or, Bool.or_true, ite_true, knownTrue] using kept
            · simp [step, knownTrue, PointerHold]
          · simp [step, write, copy, PointerHold])
  | jump => exact Or.inr trivial

def scanSites (start : List NarrowFact × Bool) :
    List Stmt → List (Stmt × (List NarrowFact × Bool))
  | [] => []
  | s :: rest => (s,start) :: scanSites
      (transferNarrowStmt start.1 s, step start.1 start.2 s) rest

private theorem scanSites_prefix (start : List NarrowFact × Bool)
    (pre : List Stmt) (s : Stmt) (rest : List Stmt) :
    (s, scanFrom start pre) ∈ scanSites start (pre ++ s :: rest) := by
  induction pre generalizing start with
  | nil => exact List.mem_cons_self
  | cons h pre ih =>
    simpa only [List.cons_append, scanSites, scanFrom, List.foldl_cons] using
      (List.mem_cons_of_mem _
        (ih (transferNarrowStmt start.1 h, step start.1 start.2 h)))

def siteCheck (item : Stmt × (List NarrowFact × Bool)) : Bool :=
  match item with
  | (.syscall _ sym args, state) =>
      if sym == "sol_invoke_signed_c" && args == #[557,570,17,561,17]
      then state.2 else true
  | _ => true

noncomputable def certified : Bool :=
  program.entry.blocks.toList.all (fun b =>
    (scanSites (atBlock table b.id,false) b.stmts.toList).all siteCheck)

theorem checked : certified = true := by decide +kernel

/-- Every reached native CPI signer group points at the actual three-descriptor
workspace buffer, after both helper calls and intervening stack writes. -/
theorem reached_site {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 16) .b8 = x.initStackSp - 256 := by
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  have live := reached room reach
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, facts, word⟩
  · exact False.elim (impossible rfl)
  · have allBlock := List.all_eq_true.mp checked b member
    have site := scanSites_prefix (atBlock table b.id,false) pre
      (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17]) rest
    rw [← equation] at site
    have atSite := List.all_eq_true.mp allBlock _ site
    have known : (scanFrom (atBlock table b.id,false) pre).2 = true := by
      simpa only [siteCheck, beq_self_eq_true, Bool.true_and,
        ite_true] using atSite
    have value := word known
    rw [stackEq] at value
    simpa only [show signExt16 (-16) = -(16 : UInt64) by decide,
      show signExt16 (-256) = -(256 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using value

theorem reached_any {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 16) .b8 = x.initStackSp - 256 := by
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

end VaultV1.Proofs.MachineCpiSignerGroupPointer
