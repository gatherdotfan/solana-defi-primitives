import VaultV1.Proofs.SourceCreationPreflight
import VaultV1.Proofs.SourceSquadsConfigurationReadyBridge
import VaultV1.Proofs.SourceCreationModelAfterPreflight
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationThroughConfiguration

/-- Source execution from the first creation policy check through the complete
Squads configuration validation, including every native Rent and policy failure.
An accepted execution carries the exact initializer inputs. -/
theorem all_outcomes (s : SvmState)
    (buffer sp vault custody multisig keyA keyB keyC system instructions ix programId : Ptr)
    (env funds : MonoEnv)
    (ready : SourceCreationAdmission.Ready env vault custody keyA keyB keyC system instructions programId)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h105 : env.vars 105 = some (.scalar ix))
    (pointer : env.vars 6 = some (.scalar buffer))
    (fundsJoin : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,funds.vars,funds.jps⟩)
    (nonzero : buffer ≠ 0) (low : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0) :
    (∃ t next,
      SourceCreationPreflight.action buffer vault custody keyA keyB keyC system instructions programId s = .ok () t ∧
      SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId s =
        SourceSquadsInitialization.action (buffer + 24) buffer multisig custody vault keyA keyB keyC
          system programId
          (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
          (t.readU8 (ix + 1)) t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_684 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      SourceSquadsInitialization.Ready next (buffer + 24) buffer multisig custody vault
        keyA keyB keyC system programId
        (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
        (t.readU8 (ix + 1))) ∨
    ∃ error, ∃ t : SvmState, error ≠ 0 ∧
      SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId s =
        .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,t.mem,t.toMeta⟩) := by
  rcases SourceCreationPreflight.all_outcomes s buffer sp vault custody keyA keyB keyC
    system instructions programId env funds ready pointer fundsJoin nonzero low aligned with
    ⟨t,e,raw,run,trace,post,h338,h336,h339,h340,h342,h343,h344,frame,
      ⟨captured,jps,capturedFrame⟩⟩ | ⟨error,t,nonzero,run,trace⟩
  · have old (v : Nat) (hv : v < 111) : e.vars v = env.vars v := frame v hv
    have admission : SourceCreationAdmission.Ready e vault custody keyA keyB keyC system instructions programId := by
      constructor
      · exact (old 12 (by decide)).trans ready.h12
      · exact (old 103 (by decide)).trans ready.h103
      · exact (old 109 (by decide)).trans ready.h109
      · exact (old 28 (by decide)).trans ready.h28
      · exact (old 45 (by decide)).trans ready.h45
      · exact (old 19 (by decide)).trans ready.h19
      · exact (old 48 (by decide)).trans ready.h48
      · exact (old 51 (by decide)).trans ready.h51
      · exact (old 11 (by decide)).trans ready.h11
      · exact (old 57 (by decide)).trans ready.h57
      · exact (old 73 (by decide)).trans ready.h73
      · exact (old 72 (by decide)).trans ready.h72
      · exact (old 106 (by decide)).trans ready.h106
      · exact (old 26 (by decide)).trans ready.h26
      · exact (old 54 (by decide)).trans ready.h54
      · exact (old 39 (by decide)).trans ready.h39
    have e42 := (old 42 (by decide)).trans h42
    have e105 := (old 105 (by decide)).trans h105
    have e6 := (old 6 (by decide)).trans pointer
    rcases SourceSquadsConfigurationCompleteSource.all_outcomes t sp ix multisig buffer
      (AccountView.keyPtr keyA) (AccountView.keyPtr keyB) (AccountView.keyPtr keyC)
      e captured e105 admission.h19 h343 e42 admission.h73 admission.h72
      post.h284 admission.h11 post.sysvar.h161 post.sysvar.h168 post.h289
      post.h278 admission.h28 post.sysvar.h175 post.sysvar.h182 post.h273
      h339 admission.h26 e6 post.sysvar.h224 post.h132 post.h133 post.h137
      jps capturedFrame with
      ⟨next,configTrace,h302,h336',h348,configFrame,configRun⟩ |
        ⟨illegal,configRun⟩ | ⟨invalid,configRun⟩
    · have initializer := SourceSquadsConfigurationReadyBridge.ready t s ix multisig buffer
        custody vault keyA keyB keyC system instructions programId e captured next
        admission post e42 e6 post.sysvar.h180 post.sysvar.h175 post.sysvar.h182
        post.sysvar.h161 post.sysvar.h168 capturedFrame h302 h336' h348 configFrame
      have bodyRun := SourceCreationModelAfterPreflight.after_success s t buffer vault custody
        multisig keyA keyB keyC system instructions ix programId run configRun
      have bumpEq : Squads.bumpOffset t multisig =
          (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127) := by
        simp [Squads.bumpOffset,AccountView.dataPtr,ABI.accDataOffset,beq_iff_eq]
      rw [bumpEq] at bodyRun
      exact Or.inl ⟨t,next,run,bodyRun,SourceHelpers.steps_trans trace configTrace,initializer⟩
    · exact Or.inr ⟨Err.illegalOwner,t,by decide,
        SourceCreationModelAfterPreflight.after_config_error s t buffer vault custody multisig
          keyA keyB keyC system instructions ix programId Err.illegalOwner run configRun,
        SourceHelpers.steps_trans trace illegal⟩
    · exact Or.inr ⟨Err.invalidAccountData,t,by decide,
        SourceCreationModelAfterPreflight.after_config_error s t buffer vault custody multisig
          keyA keyB keyC system instructions ix programId Err.invalidAccountData run configRun,
        SourceHelpers.steps_trans trace invalid⟩
  · exact Or.inr ⟨error,t,nonzero,
      SourceCreationModelAfterPreflight.after_preflight_error s t buffer vault custody multisig
        keyA keyB keyC system instructions ix programId error run,trace⟩

/-- Full authoritative creation-body agreement with the extracted source,
including all rejection codes and native host aborts. -/
theorem body_relates (s : SvmState)
    (buffer sp vault custody multisig keyA keyB keyC system instructions ix programId : Ptr)
    (env funds : MonoEnv)
    (ready : SourceCreationAdmission.Ready env vault custody keyA keyB keyC system instructions programId)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h105 : env.vars 105 = some (.scalar ix))
    (pointer : env.vars 6 = some (.scalar buffer))
    (fundsJoin : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,funds.vars,funds.jps⟩)
    (nonzero : buffer ≠ 0) (low : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0) :
    SourceCreationOutcome.Relates
      (SourceCreationModel.body buffer vault custody multisig keyA keyB keyC system instructions ix programId)
      s ArtifactFrontier.code_1193 env sp := by
  rcases all_outcomes s buffer sp vault custody multisig keyA keyB keyC system instructions
    ix programId env funds ready h42 h105 pointer fundsJoin nonzero low aligned with
    ⟨t,next,run,bodyRun,trace,initializer⟩ | ⟨error,t,nonzero,bodyRun,trace⟩
  · exact SourceCreationOutcome.prepend _ _ s t ArtifactFrontier.code_1193
      ArtifactFrontier.code_684 env next sp bodyRun trace
      (SourceSquadsInitialization.all_outcomes t (buffer + 24) buffer sp multisig
        custody vault keyA keyB keyC system programId
        (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
        (t.readU8 (ix + 1)) next initializer)
  · apply Or.inl
    change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
    simpa [SolanaM.runEntry,bodyRun,beq_iff_eq,nonzero] using trace

/-- From creation admission to a final source return or an actual native-host
trap, including both System CPIs in the accepted initialization branch. -/
theorem source_reaches_terminal (s : SvmState)
    (buffer sp vault custody multisig keyA keyB keyC system instructions ix programId : Ptr)
    (env funds : MonoEnv)
    (ready : SourceCreationAdmission.Ready env vault custody keyA keyB keyC system instructions programId)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h105 : env.vars 105 = some (.scalar ix))
    (pointer : env.vars 6 = some (.scalar buffer))
    (fundsJoin : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,funds.vars,funds.jps⟩)
    (nonzero : buffer ≠ 0) (low : buffer.toNat < ACC_MEM_LO.toNat)
    (aligned : buffer.toNat % 8 = 0) :
    (∃ code, ∃ t : SvmState, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨code,t.mem,t.toMeta⟩)) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩) .trapped := by
  rcases all_outcomes s buffer sp vault custody multisig keyA keyB keyC system instructions
    ix programId env funds ready h42 h105 pointer fundsJoin nonzero low aligned with
    ⟨t,next,run,bodyRun,trace,initializer⟩ | ⟨error,t,nonzero,bodyRun,trace⟩
  · rcases SourceSquadsInitialization.all_outcomes t (buffer + 24) buffer sp multisig
      custody vault keyA keyB keyC system programId
      (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
      (t.readU8 (ix + 1)) next initializer with normal | ⟨error,u,failed,abort⟩
    · refine Or.inl ⟨(SolanaM.runEntry
          (SourceSquadsInitialization.action (buffer + 24) buffer multisig custody vault
            keyA keyB keyC system programId
            (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
            (t.readU8 (ix + 1))) t).1,
          (SolanaM.runEntry
          (SourceSquadsInitialization.action (buffer + 24) buffer multisig custody vault
            keyA keyB keyC system programId
            (if t.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
            (t.readU8 (ix + 1))) t).2,?_⟩
      exact SourceHelpers.steps_trans trace normal
    · exact Or.inr (SourceHelpers.steps_trans trace abort)
  · exact Or.inl ⟨error,t,trace⟩

end VaultV1.Proofs.SourceCreationThroughConfiguration
