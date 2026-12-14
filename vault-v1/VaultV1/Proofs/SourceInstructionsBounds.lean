import VaultV1.Proofs.SourceInstructionsModel
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsBounds

theorem half_mask (n : UInt16) : n.toUInt64 &&& 65535 = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt16.toNat_toUInt64]
  change n.toNat &&& (2 ^ 16 - 1) = n.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt n.toNat_lt]

theorem shift_one_double (n : UInt64) : n <<< 1 = 2 * n := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, UInt64.toNat_mul, Nat.mul_comm]

def data (account : Ptr) : Ptr := account + 88
def length (s : SvmState) (account : Ptr) : UInt64 := s.readU64 (account + 80)
def payload (s : SvmState) (account : Ptr) : UInt64 := length s account - 2
def count (s : SvmState) (account : Ptr) : UInt64 := (s.readU16 (data account)).toUInt64
def current (s : SvmState) (account : Ptr) : UInt64 := (s.readU16 (data account + payload s account)).toUInt64
def tableEnd (s : SvmState) (account : Ptr) : UInt64 := 2 + 2 * count s account
def offset (s : SvmState) (account : Ptr) : UInt64 :=
  (s.readU16 (data account + (2 + 2 * current s account))).toUInt64
def metasStart (s : SvmState) (account : Ptr) : UInt64 := offset s account + 2
def metasEnd (s : SvmState) (account : Ptr) : UInt64 := metasStart s account + 264

theorem accepts (s : SvmState) (sp account : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (h11 : env.vars 11 = some (.scalar 8))
    (minLength : 4 ≤ length s account)
    (currentBound : current s account < count s account)
    (tableBound : tableEnd s account ≤ payload s account)
    (offsetLo : tableEnd s account ≤ offset s account)
    (offsetHi : metasStart s account ≤ payload s account)
    (accountCount : (s.readU16 (data account + offset s account)).toUInt64 = 8)
    (metasBound : metasEnd s account + 34 ≤ payload s account) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1113 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1066 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 175 = some (.scalar 80) ∧
      next.vars 180 = some (.scalar 4) ∧
      next.vars 182 = some (.scalar 88) ∧
      next.vars 183 = some (.scalar (data account)) ∧
      next.vars 187 = some (.scalar (payload s account)) ∧
      next.vars 206 = some (.scalar (metasStart s account)) ∧
      next.vars 211 = some .erased ∧
      next.vars 215 = some (.scalar (metasEnd s account)) ∧
      next.vars 219 = some (.scalar (data account + metasEnd s account)) ∧
      (∀ v, v < 175 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  simp only [length,current,count,tableEnd,payload,offset,metasStart,metasEnd,data] at minLength currentBound tableBound offsetLo offsetHi accountCount metasBound
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h57,h172,h103,h19,h11] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,
            ← svmState_readU16_eq_loadBytes,half_mask,show (1 : UInt64) &&& 63 = 1 by decide,shift_one_double,boolW,
            minLength,currentBound,tableBound,offsetLo,offsetHi,accountCount,metasBound,beq_iff_eq]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        ] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        ] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        ] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        data] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        length,payload] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        length,current,payload,offset,metasStart,data] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        ] <;> rfl
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
        length,current,payload,offset,metasStart,metasEnd,data] <;> rfl
    · simp only [SourceReserve.lookup_bind,↓reduceIte,
        length,current,payload,offset,metasStart,metasEnd,data,SourceHelpers.word_mask] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 175 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 175 ∧ v ≠ 176 ∧ v ≠ 177 ∧ v ≠ 178 ∧ v ≠ 179 ∧
          v ≠ 180 ∧ v ≠ 181 ∧ v ≠ 182 ∧ v ≠ 183 ∧ v ≠ 184 ∧
          v ≠ 185 ∧ v ≠ 186 ∧ v ≠ 187 ∧ v ≠ 188 ∧ v ≠ 189 ∧
          v ≠ 190 ∧ v ≠ 191 ∧ v ≠ 192 ∧ v ≠ 193 ∧ v ≠ 194 ∧
          v ≠ 195 ∧ v ≠ 196 ∧ v ≠ 197 ∧ v ≠ 198 ∧ v ≠ 199 ∧
          v ≠ 200 ∧ v ≠ 201 ∧ v ≠ 202 ∧ v ≠ 203 ∧ v ≠ 204 ∧
          v ≠ 205 ∧ v ≠ 206 ∧ v ≠ 207 ∧ v ≠ 208 ∧ v ≠ 209 ∧
          v ≠ 210 ∧ v ≠ 211 ∧ v ≠ 212 ∧ v ≠ 213 ∧ v ≠ 214 ∧
          v ≠ 215 ∧ v ≠ 216 ∧ v ≠ 217 ∧ v ≠ 218 ∧ v ≠ 219 :=
        ⟨neq 175 (by decide), neq 176 (by decide), neq 177 (by decide), neq 178 (by decide),
          neq 179 (by decide), neq 180 (by decide), neq 181 (by decide), neq 182 (by decide),
          neq 183 (by decide), neq 184 (by decide), neq 185 (by decide), neq 186 (by decide),
          neq 187 (by decide), neq 188 (by decide), neq 189 (by decide), neq 190 (by decide),
          neq 191 (by decide), neq 192 (by decide), neq 193 (by decide), neq 194 (by decide),
          neq 195 (by decide), neq 196 (by decide), neq 197 (by decide), neq 198 (by decide),
          neq 199 (by decide), neq 200 (by decide), neq 201 (by decide), neq 202 (by decide),
          neq 203 (by decide), neq 204 (by decide), neq 205 (by decide), neq 206 (by decide),
          neq 207 (by decide), neq 208 (by decide), neq 209 (by decide), neq 210 (by decide),
          neq 211 (by decide), neq 212 (by decide), neq 213 (by decide), neq 214 (by decide),
          neq 215 (by decide), neq 216 (by decide), neq 217 (by decide), neq 218 (by decide),
          neq 219 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceInstructionsBounds
