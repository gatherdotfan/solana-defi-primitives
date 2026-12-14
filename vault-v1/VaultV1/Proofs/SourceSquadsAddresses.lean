import VaultV1.Proofs.SourceSquadsMultisigStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsAddresses

structure Ready (env : MonoEnv) (buf multisig custody bumpOff workspace : Ptr) (index : UInt8) : Prop where
  h348 : env.vars 348 = some .erased
  h39 : env.vars 39 = some (.scalar (custody))
  h42 : env.vars 42 = some (.scalar (multisig))
  h6 : env.vars 6 = some (.scalar (workspace))
  h73 : env.vars 73 = some (.scalar (255))
  h72 : env.vars 72 = some (.scalar (Err.invalidAccountData))
  h273 : env.vars 273 = some (.scalar (0))
  h278 : env.vars 278 = some (.scalar (3))
  h180 : env.vars 180 = some (.scalar (4))
  h19 : env.vars 19 = some (.scalar (1))
  h11 : env.vars 11 = some (.scalar (8))
  h161 : env.vars 161 = some (.scalar (16))
  h168 : env.vars 168 = some (.scalar (24))
  h284 : env.vars 284 = some (.scalar (40))
  h336 : env.vars 336 = some (.scalar (32))
  h302 : env.vars 302 = some (.scalar (5))
  h292 : env.vars 292 = some (.scalar (multisig + 88))
  h294 : env.vars 294 = some (.scalar (buf))
  h296 : env.vars 296 = some (.scalar (0x6823e247cec48106))
  h300 : env.vars 300 = some (.scalar (0x09af87c85e55b1b8))
  h293 : env.vars 293 = some (.scalar (0xf5a36cb6fb7efc2e))
  h298 : env.vars 298 = some (.scalar (0xa8b79cacd468bf2f))
  h299 : env.vars 299 = some (.scalar (index.toUInt64))
  h301 : env.vars 301 = some (.scalar (bumpOff))

/-- Complete actual Squads address-validation source correspondence. The current
state and native outcomes are unrestricted; every rejection and host abort is
preserved, and an accepted result reaches the actual Vault initializer. -/
theorem all_outcomes (s : SvmState) (buf sp multisig custody bumpOff workspace : Ptr) (index : UInt8)
    (env : MonoEnv) (ready : Ready env buf multisig custody bumpOff workspace index) :
    (∃ t next,
      Squads.validateAddressesAt buf multisig custody index bumpOff s = .ok () t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_684 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_585 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 377 = some (.scalar 56) ∧
      next.vars 435 = some (.scalar Err.invalidSeeds) ∧
      next.vars 472 = some (.scalar (custody + 8)) ∧
      next.vars 475 = some .erased ∧
      next.vars 476 = some (.scalar 184) ∧
      next.vars 477 = some (.scalar (workspace + 184)) ∧
      (∀ v, v < 367 → next.vars v = env.vars v) ∧ next.jps = env.jps) ∨
    ∃ error t, Squads.validateAddressesAt buf multisig custody index bumpOff s = .err error t ∧
      (MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_684 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨(if error == 0 then Err.customBase else error),t.mem,t.toMeta⟩) ∨
       MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_684 env [] ⟨s.mem,s.toMeta,sp⟩) .trapped) := by
  by_cases marker : s.mem custody = ABI.nonDupMarker
  · obtain ⟨marked,markTrace,markUnit,markFrame,markJoins⟩ :=
      SourceSquadsGuards.marker_accepts s sp custody env [] ready.h39 ready.h348 ready.h73 marker
    obtain ⟨prepared,prepareTrace,p32,p40,n48,p48,n49,p49,n56,p56,n120,p120,p8,p16,p24,
      seedLabel,label,d8,d16,d24,createKey,d32,d40,unit,prepareFrame,prepareJoins⟩ :=
      SourceSquadsPreparation.prepares s buf sp multisig index marked []
        ((markFrame 294 (by decide)).trans ready.h294)
        ((markFrame 336 (by decide)).trans ready.h336)
        ((markFrame 284 (by decide)).trans ready.h284)
        ((markFrame 11 (by decide)).trans ready.h11)
        ((markFrame 161 (by decide)).trans ready.h161)
        ((markFrame 168 (by decide)).trans ready.h168)
        ((markFrame 292 (by decide)).trans ready.h292)
        ((markFrame 296 (by decide)).trans ready.h296)
        ((markFrame 300 (by decide)).trans ready.h300)
        ((markFrame 293 (by decide)).trans ready.h293)
        ((markFrame 298 (by decide)).trans ready.h298)
        ((markFrame 299 (by decide)).trans ready.h299)
        markUnit
    have original (v : MonoVar) (small : v < 367) : prepared.vars v = env.vars v :=
      (prepareFrame v (Nat.lt_trans small (by decide))).trans (markFrame v small)
    cases call : sysTryFindProgramAddress (buf + 56) 3 buf (buf + 120) (buf + 49)
      (SquadsAddresses.prepared s buf multisig index) with
    | err error t =>
      refine Or.inr ⟨error,t,?_,Or.inr ?_⟩
      · rw [SourceSquadsAddressModel.addresses_run]
        simp [marker,tryFindProgramAddress,Bind.bind,SolanaM.bind,call]
      · exact SourceHelpers.steps_trans markTrace (SourceHelpers.steps_trans prepareTrace
          (SourceSquadsPda.multisig_abort (SquadsAddresses.prepared s buf multisig index) t buf sp error prepared []
            p56 ((original 278 (by decide)).trans ready.h278)
            ((original 294 (by decide)).trans ready.h294) p120 p49 call))
    | ok rc first =>
      have findTrace := SourceSquadsPda.multisig_normal (SquadsAddresses.prepared s buf multisig index)
        first buf sp rc prepared [] p56 ((original 278 (by decide)).trans ready.h278)
        ((original 294 (by decide)).trans ready.h294) p120 p49 call
      have bindOld (v : MonoVar) (small : v < 431) :
          (prepared.bind 431 (.scalar rc)).vars v = prepared.vars v := by
        simp only [SourceReserve.lookup_bind,show v ≠ 431 from Nat.ne_of_lt small,↓reduceIte]
      have origin (v : MonoVar) (small : v < 367) :
          (prepared.bind 431 (.scalar rc)).vars v = env.vars v :=
        (bindOld v (Nat.lt_trans small (by decide))).trans (original v small)
      have equation : Squads.validateAddressesAt buf multisig custody index bumpOff s =
          SourceSquadsAddressModel.multisigChecks buf multisig custody bumpOff rc first := by
        rw [SourceSquadsAddressModel.addresses_run]
        simp [marker,tryFindProgramAddress,Bind.bind,SolanaM.bind,call]
      rcases SourceSquadsMultisigStep.all_outcomes first buf sp multisig custody bumpOff workspace rc
        (prepared.bind 431 (.scalar rc))
        (by rfl)
        ((origin 273 (by decide)).trans ready.h273)
        ((origin 42 (by decide)).trans ready.h42)
        ((origin 11 (by decide)).trans ready.h11)
        ((bindOld 380 (by decide)).trans p120)
        ((origin 292 (by decide)).trans ready.h292)
        ((origin 301 (by decide)).trans ready.h301)
        ((bindOld 376 (by decide)).trans p49)
        ((bindOld 414 (by decide)).trans d16)
        ((bindOld 418 (by decide)).trans d24)
        ((origin 336 (by decide)).trans ready.h336)
        ((bindOld 423 (by decide)).trans d32)
        ((bindOld 372 (by decide)).trans p40)
        ((bindOld 427 (by decide)).trans d40)
        ((origin 302 (by decide)).trans ready.h302)
        ((bindOld 378 (by decide)).trans p56)
        ((bindOld 373 (by decide)).trans n48)
        ((bindOld 374 (by decide)).trans p48)
        ((bindOld 377 (by decide)).trans n56)
        ((origin 19 (by decide)).trans ready.h19)
        ((origin 180 (by decide)).trans ready.h180)
        ((origin 294 (by decide)).trans ready.h294)
        ((origin 39 (by decide)).trans ready.h39)
        ((origin 6 (by decide)).trans ready.h6)
        with accepted | rejected
      · obtain ⟨t,next,run,tail,error,key,unit,offset,buffer,frame,joins⟩ := accepted
        refine Or.inl ⟨t,next,equation.trans run,
          SourceHelpers.steps_trans markTrace (SourceHelpers.steps_trans prepareTrace
            (SourceHelpers.steps_trans findTrace tail)),?_,error,key,unit,offset,buffer,?_,?_⟩
        · exact (frame 377 (by decide)).trans ((bindOld 377 (by decide)).trans n56)
        · intro v small
          exact (frame v (Nat.lt_trans small (by decide))).trans (origin v small)
        · exact joins.trans (prepareJoins.trans markJoins)
      · obtain ⟨error,t,run,tail⟩ := rejected
        refine Or.inr ⟨error,t,equation.trans run,?_⟩
        rcases tail with normal | abort
        · exact Or.inl (SourceHelpers.steps_trans markTrace (SourceHelpers.steps_trans prepareTrace
            (SourceHelpers.steps_trans findTrace normal)))
        · exact Or.inr (SourceHelpers.steps_trans markTrace (SourceHelpers.steps_trans prepareTrace
            (SourceHelpers.steps_trans findTrace abort)))
  · refine Or.inr ⟨Err.invalidAccountData,s,?_,Or.inl ?_⟩
    · rw [SourceSquadsAddressModel.addresses_run]
      simp [marker]
    · exact SourceSquadsGuards.marker_rejects s sp custody env
        ready.h39 ready.h348 ready.h73 ready.h72 marker

end VaultV1.Proofs.SourceSquadsAddresses
