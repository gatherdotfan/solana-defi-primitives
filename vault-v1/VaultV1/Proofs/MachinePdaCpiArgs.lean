import VaultV1.Proofs.MachineRegisterSites
import VaultV1.Proofs.MachineCpiSite
open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaCpiArgs
open ArtifactMachine MachineRegisterSites

private theorem cpi_values (ir : IRState)
    (sound : NarrowFactsHold [.stackBase 557 (-168), .stackBase 570 (-112),
      .reg (.eqImm 17 1), .stackBase 561 (-16)] ir) :
    evalCallArgs ir #[557,570,17,561,17] =
      (ir.stackPtr - 168, ir.stackPtr - 112, 1, ir.stackPtr - 16, 1) := by
  have p := sound (.stackBase 557 (-168)) (by simp)
  have i := sound (.stackBase 570 (-112)) (by simp)
  have n := sound (.reg (.eqImm 17 1)) (by simp)
  have s := sound (.stackBase 561 (-16)) (by simp)
  change ir.vregs 557 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-168) at p
  change ir.vregs 570 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-112) at i
  change ir.vregs 17 = 1 at n
  change ir.vregs 561 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-16) at s
  simp [evalCallArgs, p, i, n, s,
    show LeanSVM.Compiler.Proofs.signExt16 (-168) = -(168 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-112) = -(112 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-16) = -(16 : UInt64) by decide, UInt64.add_neg_eq_sub]

/-- Both actually reached native CPI calls use the source's exact marshalling
buffer, singleton info and signer-group pointer in the real entry workspace. -/
theorem reached_cpi_args {x : LowerObservation.Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    evalCallArgs ir args =
      (x.initStackSp - 168, x.initStackSp - 112, 1, x.initStackSp - 16, 1) := by
  obtain ⟨needs, req, sound⟩ := reached_requirements reach
  change (if args == #[557,570,17,561,17] then some
    [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1), .stackBase 561 (-16)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[557,570,17,561,17] := eq_of_beq same
    subst args
    cases req
    rw [cpi_values ir sound, (MachineReach.syscall_entry reach).2.2.2.2]
  · cases req

private theorem squads_values (ir : IRState) (count : VReg) (n : UInt64)
    (sound : NarrowFactsHold [.stackBase 503 (-368), .reg (.eqImm count n), .stackBase 445 (-424),
      .stackBase 505 (-304), .stackBase 501 (-375)] ir) :
    evalCallArgs ir #[503,count,445,505,501] =
      (ir.stackPtr - 368, n, ir.stackPtr - 424, ir.stackPtr - 304, ir.stackPtr - 375) := by
  have p := sound (.stackBase 503 (-368)) (by simp)
  have c := sound (.reg (.eqImm count n)) (by simp)
  have k := sound (.stackBase 445 (-424)) (by simp)
  have a := sound (.stackBase 505 (-304)) (by simp)
  have b := sound (.stackBase 501 (-375)) (by simp)
  change ir.vregs 503 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-368) at p
  change ir.vregs count = n at c
  change ir.vregs 445 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-424) at k
  change ir.vregs 505 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-304) at a
  change ir.vregs 501 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-375) at b
  simp [evalCallArgs, p, c, k, a, b,
    show LeanSVM.Compiler.Proofs.signExt16 (-368) = -(368 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-424) = -(424 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-304) = -(304 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-375) = -(375 : UInt64) by decide, UInt64.add_neg_eq_sub]

private theorem vault_values (ir : IRState)
    (sound : NarrowFactsHold [.stackBase 534 (-256), .reg (.eqImm 209 2),
      .stackBase 535 (-208), .stackBase 536 (-176)] ir) :
    evalCallArgs ir #[534,209,212,535,536] =
      (ir.stackPtr - 256, 2, ir.vregs 212, ir.stackPtr - 208, ir.stackPtr - 176) := by
  have p := sound (.stackBase 534 (-256)) (by simp)
  have n := sound (.reg (.eqImm 209 2)) (by simp)
  have a := sound (.stackBase 535 (-208)) (by simp)
  have b := sound (.stackBase 536 (-176)) (by simp)
  change ir.vregs 534 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-256) at p
  change ir.vregs 209 = 2 at n
  change ir.vregs 535 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-208) at a
  change ir.vregs 536 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-176) at b
  simp [evalCallArgs, p, n, a, b,
    show LeanSVM.Compiler.Proofs.signExt16 (-256) = -(256 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-208) = -(208 : UInt64) by decide,
    show LeanSVM.Compiler.Proofs.signExt16 (-176) = -(176 : UInt64) by decide, UInt64.add_neg_eq_sub]

theorem reached_multisig_args {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    evalCallArgs ir #[503,323,445,505,501] =
      (x.initStackSp - 368, 3, x.initStackSp - 424,
        x.initStackSp - 304, x.initStackSp - 375) := by
  obtain ⟨needs, req, sound⟩ := reached_requirements reach
  have selected : needs = [.stackBase 503 (-368), .reg (.eqImm 323 3),
      .stackBase 445 (-424), .stackBase 505 (-304), .stackBase 501 (-375)] := by
    simpa [MachineRegisterSites.required] using req.symm
  subst needs
  rw [squads_values ir 323 3 sound, (MachineReach.syscall_entry reach).2.2.2.2]

theorem reached_custody_args {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    evalCallArgs ir #[503,258,445,505,501] =
      (x.initStackSp - 368, 4, x.initStackSp - 424,
        x.initStackSp - 304, x.initStackSp - 375) := by
  obtain ⟨needs, req, sound⟩ := reached_requirements reach
  have selected : needs = [.stackBase 503 (-368), .reg (.eqImm 258 4),
      .stackBase 445 (-424), .stackBase 505 (-304), .stackBase 501 (-375)] := by
    simpa [MachineRegisterSites.required] using req.symm
  subst needs
  rw [squads_values ir 258 4 sound, (MachineReach.syscall_entry reach).2.2.2.2]

theorem reached_vault_args {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    evalCallArgs ir #[534,209,212,535,536] =
      (x.initStackSp - 256, 2, ir.vregs 212,
        x.initStackSp - 208, x.initStackSp - 176) := by
  obtain ⟨needs, req, sound⟩ := reached_requirements reach
  have selected : needs = [.stackBase 534 (-256), .reg (.eqImm 209 2),
      .stackBase 535 (-208), .stackBase 536 (-176)] := by
    simpa [MachineRegisterSites.required] using req.symm
  subst needs
  rw [vault_values ir sound, (MachineReach.syscall_entry reach).2.2.2.2]

/-- Every reached PDA call has one of the three exact workspace layouts and
seed counts. The Vault program-key argument remains the actual dynamic parsed
register 212; this theorem does not assume its account-memory provenance. -/
theorem reached_pda_args {x : LowerObservation.Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env) :
    evalCallArgs ir args = (x.initStackSp - 368, 3, x.initStackSp - 424, x.initStackSp - 304, x.initStackSp - 375) ∨
    evalCallArgs ir args = (x.initStackSp - 368, 4, x.initStackSp - 424, x.initStackSp - 304, x.initStackSp - 375) ∨
    evalCallArgs ir args = (x.initStackSp - 256, 2, ir.vregs 212, x.initStackSp - 208, x.initStackSp - 176) := by
  obtain ⟨needs, req, sound⟩ := reached_requirements reach
  change (if args == #[503,323,445,505,501] then some
    [.stackBase 503 (-368), .reg (.eqImm 323 3), .stackBase 445 (-424), .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[503,258,445,505,501] then some
    [.stackBase 503 (-368), .reg (.eqImm 258 4), .stackBase 445 (-424), .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[534,209,212,535,536] then some
    [.stackBase 534 (-256), .reg (.eqImm 209 2), .stackBase 535 (-208), .stackBase 536 (-176)] else none) = some needs at req
  have stack := (MachineReach.syscall_entry reach).2.2.2.2
  split at req
  · rename_i same
    have argsEq : args = #[503,323,445,505,501] := eq_of_beq same
    subst args; cases req
    exact Or.inl (by rw [squads_values ir 323 3 sound, stack])
  · split at req
    · rename_i same
      have argsEq : args = #[503,258,445,505,501] := eq_of_beq same
      subst args; cases req
      exact Or.inr (Or.inl (by rw [squads_values ir 258 4 sound, stack]))
    · split at req
      · rename_i same
        have argsEq : args = #[534,209,212,535,536] := eq_of_beq same
        subst args; cases req
        exact Or.inr (Or.inr (by rw [vault_values ir sound, stack]))
      · cases req

/-- The reached CPI tuple is exactly the source marshalling ABI tuple used by
MachineCpiSource; no source-buffer or register equality is assumed. -/
theorem reached_cpi_source_args {x : LowerObservation.Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    evalCallArgs ir args = MachineCpiSite.args (x.initStackSp - 448 + 280) := by
  rw [reached_cpi_args reach]
  simp only [MachineCpiSite.args, UInt64.sub_eq_add_neg, UInt64.add_assoc]
  rfl

end VaultV1.Proofs.MachinePdaCpiArgs
