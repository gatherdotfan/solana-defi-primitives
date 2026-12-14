import VaultV1.Proofs.SourceCreationRentStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationOwner

private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by
  decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by
  decide +kernel

/-- The four actual Squads owner-word checks reach the next configuration guard. -/
theorem accepts (s : SvmState) (sp multisig : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h284 : env.vars 284 = some (.scalar 40))
    (h353 : env.vars 353 = some .erased)
    (w0 : s.readU64 (multisig + 40) = 0x6823e247cec48106)
    :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_894 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_888 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 355 = some (.scalar (multisig + 40)) ∧
      next.vars 358 = some .erased ∧
      next.vars 359 = some (.scalar 0x6823e247cec48106) ∧
      next.jps = env.jps ∧
      (∀ v, v < 355 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h355, ?h358, ?h359, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h284] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 40) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h353,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,
          ← svmState_readU64_eq_loadBytes,w0,boolW,beq_iff_eq,↓reduceIte]
  case h355 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h358 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h359 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 355 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 355 (by decide), neq 356 (by decide), neq 357 (by decide),
      neq 358 (by decide), neq 359 (by decide), neq 360 (by decide), ↓reduceIte]

/-- The second pinned Squads owner word is checked by the next real source path. -/
theorem accepts_second (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h358 : env.vars 358 = some .erased)
    (h11 : env.vars 11 = some (.scalar 8))
    (w1 : s.readU64 (multisig + 48) = 0x09af87c85e55b1b8) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_888 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_882 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 361 = some (.scalar (multisig + 48)) ∧
      next.vars 364 = some .erased ∧
      next.vars 365 = some (.scalar 0x09af87c85e55b1b8) ∧
      next.jps = env.jps ∧
      (∀ v, v < 361 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h361, ?h364, ?h365, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h355,h11] <;> rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 48) .b8)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h358,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,
          ← svmState_readU64_eq_loadBytes,w1,boolW,beq_iff_eq,↓reduceIte]
  case h361 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      UInt64.add_assoc, UInt64.reduceAdd]
  case h364 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h365 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 361 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 361 (by decide), neq 362 (by decide), neq 363 (by decide),
      neq 364 (by decide), neq 365 (by decide), neq 366 (by decide), ↓reduceIte]

/-- The third pinned Squads owner word follows the same actual read and guard. -/
theorem accepts_third (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h364 : env.vars 364 = some .erased)
    (h161 : env.vars 161 = some (.scalar 16))
    (w2 : s.readU64 (multisig + 56) = 0xf5a36cb6fb7efc2e) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_882 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_876 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 367 = some (.scalar (multisig + 56)) ∧
      next.vars 370 = some .erased ∧
      next.vars 371 = some (.scalar 0xf5a36cb6fb7efc2e) ∧
      next.jps = env.jps ∧
      (∀ v, v < 367 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h367, ?h370, ?h371, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h355,h161] <;> rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 56) .b8)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h364,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,
          ← svmState_readU64_eq_loadBytes,w2,boolW,beq_iff_eq,↓reduceIte]
  case h367 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      UInt64.add_assoc, UInt64.reduceAdd]
  case h370 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h371 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 367 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 367 (by decide), neq 368 (by decide), neq 369 (by decide),
      neq 370 (by decide), neq 371 (by decide), neq 372 (by decide), ↓reduceIte]

/-- The fourth owner word completes the production Squads program-ID check. -/
theorem accepts_fourth (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h370 : env.vars 370 = some .erased)
    (h168 : env.vars 168 = some (.scalar 24))
    (w3 : s.readU64 (multisig + 64) = 0xa8b79cacd468bf2f) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_876 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_870 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 373 = some (.scalar (multisig + 64)) ∧
      next.vars 376 = some .erased ∧
      next.vars 377 = some (.scalar 0xa8b79cacd468bf2f) ∧
      next.jps = env.jps ∧
      (∀ v, v < 373 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h373, ?h376, ?h377, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h355,h168] <;> rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 64) .b8)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h370,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask,UInt64.add_assoc,UInt64.reduceAdd] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask,
          ← svmState_readU64_eq_loadBytes,w3,boolW,beq_iff_eq,↓reduceIte]
  case h373 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte,
      UInt64.add_assoc, UInt64.reduceAdd]
  case h376 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h377 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 373 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 373 (by decide), neq 374 (by decide), neq 375 (by decide),
      neq 376 (by decide), neq 377 (by decide), neq 378 (by decide), ↓reduceIte]

/-- All four actual owner-word guards, preserving the earlier parsed values
needed by the subsequent Squads configuration checks. -/
theorem accepts_owner (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h353 : env.vars 353 = some .erased)
    (w0 : s.readU64 (multisig + 40) = 0x6823e247cec48106)
    (w1 : s.readU64 (multisig + 48) = 0x09af87c85e55b1b8)
    (w2 : s.readU64 (multisig + 56) = 0xf5a36cb6fb7efc2e)
    (w3 : s.readU64 (multisig + 64) = 0xa8b79cacd468bf2f) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_894 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_870 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 376 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 355 → next.vars v = env.vars v) := by
  obtain ⟨e1,t1,p355,p358,_,j1,f1⟩ := accepts s sp multisig env kont h42 h284 h353 w0
  obtain ⟨e2,t2,_,p364,_,j2,f2⟩ := accepts_second s sp multisig e1 kont p355 p358
    ((f1 11 (by decide)).trans h11) w1
  have p355' : e2.vars 355 = some (.scalar (multisig + 40)) :=
    (f2 355 (by decide)).trans p355
  obtain ⟨e3,t3,_,p370,_,j3,f3⟩ := accepts_third s sp multisig e2 kont p355' p364
    ((f2 161 (by decide)).trans ((f1 161 (by decide)).trans h161)) w2
  have p355'' : e3.vars 355 = some (.scalar (multisig + 40)) :=
    (f3 355 (by decide)).trans p355'
  obtain ⟨e4,t4,_,p376,_,j4,f4⟩ := accepts_fourth s sp multisig e3 kont p355'' p370
    ((f3 168 (by decide)).trans ((f2 168 (by decide)).trans
      ((f1 168 (by decide)).trans h168))) w3
  refine ⟨e4, SourceHelpers.steps_trans t1
    (SourceHelpers.steps_trans t2 (SourceHelpers.steps_trans t3 t4)), p376,
    j4.trans (j3.trans (j2.trans j1)), ?_⟩
  intro v small
  exact (f4 v (Nat.lt_trans small (by decide))).trans
    ((f3 v (Nat.lt_trans small (by decide))).trans
      ((f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)))

end VaultV1.Proofs.SourceSquadsConfigurationOwner
