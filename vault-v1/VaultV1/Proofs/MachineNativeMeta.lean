import VaultV1.Proofs.MachineCpiHost
import VaultV1.Proofs.MachineSyscallInventory
import LeanSVM.Compiler.LowerIRBridge
import VaultV1.Proofs.MachineAuthenticHost

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
namespace VaultV1.Proofs.MachineNativeMeta
open ArtifactMachine

structure Native (md : SvmMeta) : Prop where
  handler : md.cpiHandler = defaultCpiHandler
  baseline : md.cpiBaselineMem = none
  linked : md.linkedCalleeProgs = []
  returns : md.cpiReturnDataHandler = fun _ _ => none

theorem of_state (s : SvmState) (host : MachineCpiHost.NativeHost s) :
    Native s.toMeta := ⟨host.native, host.baseline, host.linked, host.returns⟩

theorem to_state (mem : UInt64 → UInt8) (md : SvmMeta) (host : Native md) :
    MachineCpiHost.NativeHost (SvmState.ofMemMeta mem md) :=
  ⟨host.handler, host.baseline, host.linked, host.returns⟩

/-- Each actual syscall family in the compiled entry preserves native CPI
host configuration whenever it returns normally. This is a local transition
fact; the whole reached-state invariant also needs block and helper lifting. -/
theorem call_preserves {sym : String}
    {args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem : UInt64 → UInt8}
    {md md' : SvmMeta} {rv : UInt64} {post : UInt64 → UInt8}
    (listed : sym = "sol_get_rent_sysvar" ∨
      sym = "sol_try_find_program_address" ∨ sym = "sol_invoke_signed_c")
    (host : Native md)
    (run : solanaSyscallSem.call sym args mem md = some (rv, post, md')) :
    Native md' := by
  let s := SvmState.ofMemMeta mem md
  have initial : MachineCpiHost.NativeHost s := to_state mem md host
  rcases listed with rent | pda | cpi
  · subst sym
    change (match sysGetRent args.1 s with
      | .ok rc t => some (rc, t.mem, t.toMeta)
      | .err _ _ => none) = some (rv, post, md') at run
    cases step : sysGetRent args.1 s with
    | ok rc t =>
      simp only [step] at run
      cases run
      exact of_state t (MachineCpiHost.rent initial step)
    | err code t => simp only [step] at run; cases run
  · subst sym
    change (match sysTryFindProgramAddress args.1 args.2.1 args.2.2.1
      args.2.2.2.1 args.2.2.2.2 s with
      | .ok rc t => some (rc, t.mem, t.toMeta)
      | .err _ _ => none) = some (rv, post, md') at run
    cases step : sysTryFindProgramAddress args.1 args.2.1 args.2.2.1
      args.2.2.2.1 args.2.2.2.2 s with
    | ok rc t =>
      simp only [step] at run
      cases run
      exact of_state t (MachineCpiHost.pda initial step)
    | err code t => simp only [step] at run; cases run
  · subst sym
    change (match sysInvokeSignedC args.1 args.2.1 args.2.2.1
      args.2.2.2.1 args.2.2.2.2 s with
      | .ok rc t => some (rc, t.mem, t.toMeta)
      | .err _ _ => none) = some (rv, post, md') at run
    cases step : sysInvokeSignedC args.1 args.2.1 args.2.2.1
      args.2.2.2.1 args.2.2.2.2 s with
    | ok rc t =>
      simp only [step] at run
      cases run
      exact of_state t (MachineCpiHost.syscall initial step)
    | err code t => simp only [step] at run; cases run

def pure (s : Stmt) : Bool :=
  match s with
  | .syscall .. | .call .. => false
  | _ => true

theorem helpers_pure : program.helpers.toList.all (fun f =>
    f.blocks.toList.all (fun b => b.stmts.toList.all pure)) = true := by
  decide +kernel

private theorem plain_of_pure {s : Stmt} (h : pure s = true) :
    LeanSVM.Compiler.LowerIRBridge.isPlainStmt s = true := by
  cases s <;> simp [pure, LeanSVM.Compiler.LowerIRBridge.isPlainStmt] at h ⊢

theorem pure_stmts {fuel : Nat} {ss : List Stmt} {ir post : IRState}
    {md md' : SvmMeta} (all : ss.all pure = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir md =
      some (post, md')) : md' = md := by
  induction ss generalizing ir with
  | nil =>
    simp only [evalIRProgStmts_nil] at run
    cases run
    rfl
  | cons s rest ih =>
    have head := List.all_eq_true.mp all s (List.mem_cons_self ..)
    have tail : rest.all pure = true := List.all_eq_true.mpr
      (fun item member => List.all_eq_true.mp all item (List.mem_cons_of_mem s member))
    rw [LeanSVM.Compiler.LowerIRBridge.stmts_plain_eq program fuel s rest ir md
      (plain_of_pure head)] at run
    split at run
    · cases run
    · exact ih tail run

theorem helper_pure {f : Func} (member : f ∈ program.helpers.toList) :
    f.blocks.toList.all (fun b => b.stmts.toList.all pure) = true :=
  List.all_eq_true.mp helpers_pure f member

theorem pure_blocks {f : Func}
    (all : f.blocks.toList.all (fun b => b.stmts.toList.all pure) = true)
    {fuel : Nat} {bid : BlockId} {ir : IRState} {md : SvmMeta}
    {rv : UInt64} {post : UInt64 → UInt8} {md' : SvmMeta}
    (run : evalIRProgBlocks program solanaSyscallSem f fuel bid ir md =
      .halted rv post md') : md' = md := by
  induction fuel generalizing bid ir md with
  | zero =>
    simp only [evalIRProgBlocks] at run
    cases run
  | succ fuel ih =>
    rw [evalIRProgBlocks] at run
    cases found : findBlock? f.blocks.toList bid with
    | none => simp only [found] at run; cases run
    | some b =>
      simp only [found] at run
      cases stmts : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem
          fuel b.stmts.toList ir md with
      | none => simp only [stmts] at run; cases run
      | some pair =>
        rcases pair with ⟨ir1, md1⟩
        have bMember : b ∈ f.blocks.toList := List.mem_of_find?_eq_some found
        have pureBlock := List.all_eq_true.mp all b bMember
        have same := pure_stmts pureBlock stmts
        subst md1
        simp only [stmts] at run
        cases term : evalIRTerm b.term ir1 with
        | ret value =>
          simp only [term] at run
          cases run
          rfl
        | trap => simp only [term] at run; cases run
        | jump target args =>
          simp only [term] at run
          cases next : findBlock? f.blocks.toList target with
          | none => simp only [next] at run; cases run
          | some tb =>
            simp only [next] at run
            split at run
            · exact ih run
            · cases run

def allowed : Stmt → Bool
  | .syscall _ sym _ =>
      sym == "sol_get_rent_sysvar" || sym == "sol_try_find_program_address" ||
        sym == "sol_invoke_signed_c"
  | _ => true

theorem entry_allowed : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all allowed) = true := by
  decide +kernel

theorem helpers_allowed : program.helpers.toList.all (fun f =>
    f.blocks.toList.all (fun b => b.stmts.toList.all allowed)) = true := by
  decide +kernel

theorem allowed_syscall {dst : Option VReg} {sym : String} {args : Array VReg}
    (h : allowed (.syscall dst sym args) = true) :
    sym = "sol_get_rent_sysvar" ∨
      sym = "sol_try_find_program_address" ∨ sym = "sol_invoke_signed_c" := by
  by_cases rent : sym = "sol_get_rent_sysvar"
  · exact Or.inl rent
  by_cases pda : sym = "sol_try_find_program_address"
  · exact Or.inr (Or.inl pda)
  by_cases cpi : sym = "sol_invoke_signed_c"
  · exact Or.inr (Or.inr cpi)
  simp [allowed, rent, pda, cpi] at h

theorem stmts_native {fuel : Nat} {ss : List Stmt} {ir post : IRState}
    {md md' : SvmMeta} (all : ss.all allowed = true) (host : Native md)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir md =
      some (post, md')) : Native md' := by
  induction ss generalizing ir md with
  | nil =>
    simp only [evalIRProgStmts_nil] at run
    cases run
    exact host
  | cons s rest ih =>
    have head := List.all_eq_true.mp all s (List.mem_cons_self ..)
    have tail : rest.all allowed = true := List.all_eq_true.mpr
      (fun item member => List.all_eq_true.mp all item (List.mem_cons_of_mem s member))
    by_cases plain : LeanSVM.Compiler.LowerIRBridge.isPlainStmt s = true
    · rw [LeanSVM.Compiler.LowerIRBridge.stmts_plain_eq program fuel s rest ir md plain] at run
      split at run
      · cases run
      · exact ih tail host run
    · have notPlain : LeanSVM.Compiler.LowerIRBridge.isPlainStmt s = false := by
        cases h : LeanSVM.Compiler.LowerIRBridge.isPlainStmt s <;> simp_all
      rcases LeanSVM.Compiler.LowerIRBridge.not_plain notPlain with
        ⟨dst,sym,args,rfl⟩ | ⟨dst,name,args,rfl⟩
      · have listed := allowed_syscall head
        rw [evalIRProgStmts_cons_eq] at run
        cases result : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem md with
        | none => simp only [result] at run; cases run
        | some triple =>
          rcases triple with ⟨rv,mem',md1⟩
          simp only [result] at run
          exact ih tail (call_preserves listed host result) run
      · rw [evalIRProgStmts_cons_eq] at run
        cases found : findHelper? program.helpers.toList name with
        | none => simp only [found] at run; cases run
        | some hf =>
          simp only [found] at run
          split at run
          · rename_i size
            cases result : evalIRProgBlocks program solanaSyscallSem hf fuel 0
                (initFuncIRState hf (args.toList.map ir.vregs) ir.mem
                  (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) md with
            | stuck => simp only [result] at run; cases run
            | halted rv mem' md1 =>
              simp only [result] at run
              have member : hf ∈ program.helpers.toList :=
                List.mem_of_find?_eq_some found
              have same := pure_blocks (helper_pure member) result
              subst md1
              exact ih tail host run
          · cases run

/-- Native CPI host configuration persists through every actually reachable
optimized entry or helper state when supplied by the initial SDK host. -/
theorem reached {x : LeanSVM.Compiler.LowerObservation.Input}
    {f fc depth saved loc ir md}
    (initial : Native x.hostState)
    (reach : LeanSVM.Compiler.CertifiedAdmissibility.Reach
      program entryCert helperCerts x f fc depth saved loc ir md) : Native md := by
  induction reach with
  | entry => exact initial
  | body _ _ ih => exact ih
  | plain _ _ ih => exact ih
  | @syscall f fc d saved dst sym args ss ir env rv mem' env' previous run ih =>
    exact call_preserves (MachineSyscallInventory.reached_symbol previous) ih run
  | callee _ _ _ _ _ ih => exact ih
  | @resume f fc d saved dst name args ss ir env hf fuel rv mem' env' previous found arity run ih =>
    have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
    have same := pure_blocks (helper_pure member) run
    subst env'
    exact ih
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    have bMember : b ∈ f.blocks.toList := List.mem_of_find?_eq_some found
    have blockAllowed : b.stmts.toList.all allowed = true := by
      rcases MachineReach.shape previous with ⟨entry,_,_,_,_⟩ |
        ⟨helper,_,_,_,_,_⟩
      · subst f
        exact List.all_eq_true.mp entry_allowed b bMember
      · have all := List.all_eq_true.mp helpers_allowed f helper
        exact List.all_eq_true.mp all b bMember
    exact stmts_native blockAllowed ih run

/-- For the default top-level SDK transaction, every reached machine state
retains the native System CPI host metadata. -/
theorem default_reached (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    {f fc depth saved loc ir md}
    (reach : LeanSVM.Compiler.CertifiedAdmissibility.Reach
      program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
      f fc depth saved loc ir md) : Native md := by
  let s := SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler []
  have host := MachineAuthenticHost.default_native_host c metas signers ix programId
  have initial : Native
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []).hostState := by
    simpa only [SourceLinkedCpiInput.observed, LeanSVM.Compiler.LowerObservation.Input.ofSvmState]
      using of_state s host
  exact reached initial reach

/-- In particular, both reached native CPI calls under the default SDK input
have the native handler, absent baseline, empty linked list and no return-data
handler in their actual live IR host state. -/
theorem default_cpi_host (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    {f fc depth saved ir md dst args rest}
    (reach : LeanSVM.Compiler.CertifiedAdmissibility.Reach
      program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
      f fc depth saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir md) :
    MachineCpiHost.NativeHost (SvmState.ofMemMeta ir.mem md) :=
  to_state ir.mem md (default_reached c metas signers ix programId reach)

end VaultV1.Proofs.MachineNativeMeta
