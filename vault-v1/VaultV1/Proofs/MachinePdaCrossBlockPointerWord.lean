import VaultV1.Proofs.MachinePdaLocalPointerWords

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaCrossBlockPointerWord
open ArtifactMachine MachinePdaLocalPointerWords MachineRegisterTable MachineRegisterCertificate

def scanFrom (off targetOff : Int16) (start : List NarrowFact × Bool)
    (pre : List Stmt) : List NarrowFact × Bool :=
  pre.foldl (fun (fs,known) s =>
    (transferNarrowStmt fs s, stepPointer off targetOff fs known s)) start

def Holds (off targetOff : Int16) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧
      NarrowFactsHold (scanFrom off targetOff (atBlock table b.id,false) pre).1 ir ∧
      PointerHold off targetOff (scanFrom off targetOff (atBlock table b.id,false) pre).2 ir

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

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
    · simpa only [scanFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (scanFrom off targetOff (atBlock table b.id,false) pre).1
          (scanFrom off targetOff (atBlock table b.id,false) pre).2 facts word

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
      have base := MachineRegisterCertificate.reached MachineRegisterTable.checked previous
      rcases base with nonzero | sound
      · exact False.elim (nonzero rfl)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        constructor
        · simpa only [scanFrom, List.foldl_nil, found_id found] using sound
        · simp [scanFrom, PointerHold]
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨transferNarrow_sound facts run,
        MachinePdaLocalPointerWords.step_sound off targetOff fs known s ir post facts word run⟩)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨hostNarrow_sound facts, by simp [stepPointer, PointerHold]⟩)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact advance ih (fun fs known facts word =>
      ⟨hostNarrow_sound facts, by simp [stepPointer, PointerHold]⟩)
  | jump => exact Or.inr trivial

noncomputable def certified (off targetOff : Int16) (sym : String) (args : Array VReg) : Bool :=
  program.entry.blocks.toList.all (fun b =>
    (scanSites off targetOff (atBlock table b.id,false) b.stmts.toList).all (siteCheck sym args))

theorem custody_prefix_checked :
    certified (-336) (-384) "sol_try_find_program_address" #[503,258,445,505,501] = true := by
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
    have site := MachinePdaLocalPointerWords.scanSites_prefix off targetOff
      (atBlock table b.id,false) pre (.syscall dst sym args) rest
    rw [← equation] at site
    have atSite := List.all_eq_true.mp allBlock _ site
    have known : (scanFrom off targetOff (atBlock table b.id,false) pre).2 = true := by
      simpa only [siteCheck, beq_self_eq_true, Bool.true_and, ite_true,
        scanFrom] using atSite
    have value := word known
    rw [stackEq] at value
    exact value

theorem custody_prefix_word {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 336) .b8 = x.initStackSp - 384 := by
  have h := reached_site custody_prefix_checked reach
  simpa only [show signExt16 (-336) = -(336 : UInt64) by decide,
    show signExt16 (-384) = -(384 : UInt64) by decide,
    UInt64.add_neg_eq_sub] using h

end VaultV1.Proofs.MachinePdaCrossBlockPointerWord
