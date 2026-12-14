import VaultV1.Proofs.SourceSquadsConfigurationOwnerRejected
import VaultV1.Proofs.SourceSquadsModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwnerAll

theorem all_outcomes (s : SvmState) (sp ix multisig : Ptr) (env : MonoEnv)
    (h105 : env.vars 105 = some (.scalar ix))
    (h19 : env.vars 19 = some (.scalar 1))
    (h343 : env.vars 343 = some .erased)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h73 : env.vars 73 = some (.scalar 255))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_870 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)) ∧
      next.vars 376 = some .erased ∧
      next.vars 359 = some (.scalar 0x6823e247cec48106) ∧
      next.vars 365 = some (.scalar 0x09af87c85e55b1b8) ∧
      next.vars 371 = some (.scalar 0xf5a36cb6fb7efc2e) ∧
      next.vars 377 = some (.scalar 0xa8b79cacd468bf2f) ∧
      next.jps = env.jps ∧
      (∀ v, v < 347 → next.vars v = env.vars v) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .ok () s) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) ∧
      s.mem multisig = ABI.nonDupMarker ∧
      SourceSquadsModel.owner (AccountView.ownerPtr multisig) s = .err Err.illegalOwner s ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      s.mem multisig ≠ ABI.nonDupMarker := by
  by_cases hm : s.mem multisig = ABI.nonDupMarker
  · obtain ⟨e0,t0,index,p353,j0,f0⟩ :=
      SourceSquadsConfigurationPrefix.accepts s sp ix multisig env []
        h105 h19 h343 h42 h73 hm
    have e042 := (f0 42 (by decide)).trans h42
    have e0284 := (f0 284 (by decide)).trans h284
    have e0289 := (f0 289 (by decide)).trans h289
    have e011 := (f0 11 (by decide)).trans h11
    have e0161 := (f0 161 (by decide)).trans h161
    have e0168 := (f0 168 (by decide)).trans h168
    by_cases w0 : s.readU64 (multisig + 40) = 0x6823e247cec48106
    · obtain ⟨e1,t1,p355,p358,p359,j1,f1⟩ :=
        SourceSquadsConfigurationOwner.accepts s sp multisig e0 [] e042 e0284 p353 w0
      have e1289 := (f1 289 (by decide)).trans e0289
      have e111 := (f1 11 (by decide)).trans e011
      have e1161 := (f1 161 (by decide)).trans e0161
      have e1168 := (f1 168 (by decide)).trans e0168
      by_cases w1 : s.readU64 (multisig + 48) = 0x09af87c85e55b1b8
      · obtain ⟨e2,t2,_,p364,p365,j2,f2⟩ :=
          SourceSquadsConfigurationOwner.accepts_second s sp multisig e1 [] p355 p358 e111 w1
        have e2289 := (f2 289 (by decide)).trans e1289
        have e2161 := (f2 161 (by decide)).trans e1161
        have e2168 := (f2 168 (by decide)).trans e1168
        have e2355 := (f2 355 (by decide)).trans p355
        by_cases w2 : s.readU64 (multisig + 56) = 0xf5a36cb6fb7efc2e
        · obtain ⟨e3,t3,_,p370,p371,j3,f3⟩ :=
            SourceSquadsConfigurationOwner.accepts_third s sp multisig e2 [] e2355 p364 e2161 w2
          have e3289 := (f3 289 (by decide)).trans e2289
          have e3168 := (f3 168 (by decide)).trans e2168
          have e3355 := (f3 355 (by decide)).trans e2355
          by_cases w3 : s.readU64 (multisig + 64) = 0xa8b79cacd468bf2f
          · obtain ⟨e4,t4,_,p376,p377,j4,f4⟩ :=
              SourceSquadsConfigurationOwner.accepts_fourth s sp multisig e3 [] e3355 p370 e3168 w3
            refine Or.inl ⟨e4, SourceHelpers.steps_trans t0
              (SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
              (SourceHelpers.steps_trans t3 t4))),
              (f4 349 (by decide)).trans ((f3 349 (by decide)).trans
              ((f2 349 (by decide)).trans ((f1 349 (by decide)).trans index))),
              p376,
              (f4 359 (by decide)).trans ((f3 359 (by decide)).trans
                ((f2 359 (by decide)).trans p359)),
              (f4 365 (by decide)).trans ((f3 365 (by decide)).trans p365),
              (f4 371 (by decide)).trans p371,p377,
              j4.trans (j3.trans (j2.trans (j1.trans j0))), ?_,hm,?_⟩
            · intro v small
              exact (f4 v (Nat.lt_trans small (by decide))).trans
                ((f3 v (Nat.lt_trans small (by decide))).trans
                ((f2 v (Nat.lt_trans small (by decide))).trans
                ((f1 v (Nat.lt_trans small (by decide))).trans (f0 v small))))
            · simp only [SourceSquadsModel.owner_run,AccountView.ownerPtr,
                ABI.accOwnerOffset,UInt64.add_assoc,UInt64.reduceAdd,w0,w1,w2,w3,
                ↓reduceIte]
          · refine Or.inr (Or.inl ?_)
            refine ⟨SourceHelpers.steps_trans t0
              (SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
              (SourceHelpers.steps_trans t3
                (SourceSquadsConfigurationRejected.rejects_owner_fourth s sp multisig e3
                  e3355 e3168 p370 e3289 w3)))),hm,?_⟩
            simp only [SourceSquadsModel.owner_run,AccountView.ownerPtr,
              ABI.accOwnerOffset,UInt64.add_assoc,UInt64.reduceAdd,w0,w1,w2,w3,
              ↓reduceIte]
        · refine Or.inr (Or.inl ?_)
          refine ⟨SourceHelpers.steps_trans t0
            (SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
              (SourceSquadsConfigurationRejected.rejects_owner_third s sp multisig e2
                e2355 e2161 p364 e2289 w2))),hm,?_⟩
          simp only [SourceSquadsModel.owner_run,AccountView.ownerPtr,
            ABI.accOwnerOffset,UInt64.add_assoc,UInt64.reduceAdd,w0,w1,w2,
            ↓reduceIte]
      · refine Or.inr (Or.inl ?_)
        refine ⟨SourceHelpers.steps_trans t0
          (SourceHelpers.steps_trans t1
            (SourceSquadsConfigurationRejected.rejects_owner_second s sp multisig e1
              p355 e111 p358 e1289 w1)),hm,?_⟩
        simp only [SourceSquadsModel.owner_run,AccountView.ownerPtr,
          ABI.accOwnerOffset,UInt64.add_assoc,UInt64.reduceAdd,w0,w1,
          ↓reduceIte]
    · refine Or.inr (Or.inl ?_)
      refine ⟨SourceHelpers.steps_trans t0
        (SourceSquadsConfigurationRejected.rejects_owner_first s sp multisig e0
          e042 e0284 p353 e0289 w0),hm,?_⟩
      simp only [SourceSquadsModel.owner_run,AccountView.ownerPtr,
        ABI.accOwnerOffset,w0,
        ↓reduceIte]
  · exact Or.inr (Or.inr ⟨SourceSquadsConfigurationRejected.rejects_marker s sp ix multisig env
      h105 h19 h343 h42 h73 h72 hm,hm⟩)
end VaultV1.Proofs.SourceSquadsConfigurationOwnerAll
