import VaultV1.Proofs.SourceSquadsConfigurationTagChoice
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationTagJoin

def continuation (captured : MonoEnv) (a291 a292 a293 a294 a295 a296 a297 a298 a299 a300 a301 : MonoVal) : MonoEnv :=
  (((((((((((captured.bind 291 a291).bind 292 a292).bind 293 a293).bind 294 a294).bind 295 a295).bind 296 a296).bind 297 a297).bind 298 a298).bind 299 a299).bind 300 a300).bind 301 a301)

theorem jump (s : SvmState) (sp : Ptr) (env captured : MonoEnv)
    (a291 a292 a293 a294 a295 a296 a297 a298 a299 a300 a301 : MonoVal)
    (join : env.findJp 290 = some ⟨[291,292,293,294,295,296,297,298,299,300,301],
      ArtifactFrontier.code_774,captured.vars,captured.jps⟩)
    (h339 : env.vars 339 = some a291)
    (h390 : env.vars 390 = some a292)
    (h371 : env.vars 371 = some a293)
    (h428 : env.vars 428 = some a294)
    (h426 : env.vars 426 = some a295)
    (h359 : env.vars 359 = some a296)
    (h386 : env.vars 386 = some a297)
    (h377 : env.vars 377 = some a298)
    (h349 : env.vars 349 = some a299)
    (h365 : env.vars 365 = some a300)
    (h430 : env.vars 430 = some a301) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_816 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_774
        (continuation captured a291 a292 a293 a294 a295 a296 a297 a298 a299 a300 a301)
        [] ⟨s.mem,s.toMeta,sp⟩) := by
  refine .step (.jmp ?_) (.refl _)
  simp only [jmpTarget,join,evalAtoms,evalAtom,h339,h390,h371,h428,h426,
    h359,h386,h377,h349,h365,h430,continuation] <;> rfl

theorem fields (captured : MonoEnv)
    (a291 a292 a293 a294 a295 a296 a297 a298 a299 a300 a301 : MonoVal) :
    let next := continuation captured a291 a292 a293 a294 a295 a296 a297 a298 a299 a300 a301
    next.vars 291 = some a291 ∧ next.vars 292 = some a292 ∧
    next.vars 293 = some a293 ∧ next.vars 294 = some a294 ∧
    next.vars 295 = some a295 ∧ next.vars 296 = some a296 ∧
    next.vars 297 = some a297 ∧ next.vars 298 = some a298 ∧
    next.vars 299 = some a299 ∧ next.vars 300 = some a300 ∧
    next.vars 301 = some a301 ∧ next.jps = captured.jps ∧
    (∀ v, v < 291 → next.vars v = captured.vars v) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro v small
  simp only [continuation,SourceReserve.lookup_bind]
  have neq (n : Nat) (bound : 291 ≤ n) : v ≠ n := by
    intro eq
    exact (Nat.not_lt_of_ge bound) (eq ▸ small)
  simp only [neq 291 (by decide),neq 292 (by decide),neq 293 (by decide),
    neq 294 (by decide),neq 295 (by decide),neq 296 (by decide),
    neq 297 (by decide),neq 298 (by decide),neq 299 (by decide),
    neq 300 (by decide),neq 301 (by decide),↓reduceIte]
end VaultV1.Proofs.SourceSquadsConfigurationTagJoin
