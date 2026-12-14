import VaultV1.Proofs.SourceInstructionsBounds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceInstructionsBounds
namespace VaultV1.Proofs.SourceInstructionsData

/-- The seven actual read-only bounds checks in execution order. -/
def Bounds (s : SvmState) (account : Ptr) : Prop :=
  4 ≤ length s account ∧ current s account < count s account ∧
  tableEnd s account ≤ payload s account ∧ tableEnd s account ≤ offset s account ∧
  metasStart s account ≤ payload s account ∧
  (s.readU16 (data account + offset s account)).toUInt64 = 8 ∧
  metasEnd s account + 34 ≤ payload s account
instance (s : SvmState) (account : Ptr) : Decidable (Bounds s account) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The actual read-only parser through the seven bounds checks. -/
def checks (account : AccountView) : SolanaM UInt64 := do
  let len ← AccountView.dataLen account
  SolanaM.require (len >= 4) Err.invalidAccountData
  let bytes := AccountView.dataPtr account
  let payloadLength := len - 2
  let n := (← loadU16 bytes 0).toUInt64
  let index := (← loadU16 bytes payloadLength).toUInt64
  SolanaM.require (index < n) Err.invalidAccountData
  let table := 2 + 2 * n
  SolanaM.require (table <= payloadLength) Err.invalidAccountData
  let off := (← loadU16 bytes (2 + 2 * index)).toUInt64
  SolanaM.require (off >= table && off + 2 <= payloadLength) Err.invalidAccountData
  let accounts := (← loadU16 bytes off).toUInt64
  SolanaM.require (accounts == 8) Err.invalidAccountData
  let start := off + 2
  let finish := start + 264
  SolanaM.require (finish + 34 <= payloadLength) Err.invalidAccountData
  pure start

/-- The remaining actual program-ID and three fixed signer-meta checks. -/
def signerChecks (account start keyA keyB keyC programId : Ptr) : SolanaM Unit := do
  requireKeyEq (data account + (start + 264)) programId Err.invalidArgument
  requireTransactionSigner (data account + start + 99) keyA
  requireTransactionSigner (data account + start + 132) keyB
  requireTransactionSigner (data account + start + 165) keyC

theorem checks_run (s : SvmState) (account : Ptr) :
    checks account s = if Bounds s account then .ok (metasStart s account) s
      else .err Err.invalidAccountData s := by
  simp only [checks, Bounds,
    length,current,count,tableEnd,payload,offset,metasStart,metasEnd,data,
    AccountView.dataLen, AccountView.dataPtr, ABI.accDataLenOffset, ABI.accDataOffset,
    rawLoadU64,loadU16,rawLoadU16,Bind.bind,SolanaM.bind,SolanaM.require,
    Pure.pure,SolanaM.pure,UInt64.add_zero]
  by_cases a : 4 ≤ length s account
  all_goals simp only [length] at a
  all_goals simp only [a,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail,
    true_and,false_and,beq_iff_eq]
  by_cases b : current s account < count s account
  all_goals simp only [current,count,data,payload,length] at b
  all_goals simp only [b,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail,
    true_and,false_and]
  by_cases c : tableEnd s account ≤ payload s account
  all_goals simp only [tableEnd,count,data,payload,length] at c
  all_goals simp only [c,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail,
    true_and,false_and]
  by_cases d : tableEnd s account ≤ offset s account
  all_goals simp only [tableEnd,count,offset,current,data,payload,length] at d
  all_goals simp only [d,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.fail,
    true_and,false_and,Bool.true_and,Bool.false_and]
  by_cases e : metasStart s account ≤ payload s account
  all_goals simp only [metasStart,offset,current,data,payload,length] at e
  all_goals simp only [e,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail,
    true_and,false_and]
  by_cases f : (s.readU16 (data account + offset s account)).toUInt64 = 8
  all_goals simp only [offset,current,data,payload,length] at f
  all_goals simp only [f,↓reduceIte,SolanaM.pure,SolanaM.fail,
    true_and,false_and]
  by_cases g : metasEnd s account + 34 ≤ payload s account
  all_goals simp only [metasEnd,metasStart,offset,current,data,payload,length] at g
  all_goals simp only [g,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail,
    ]

/-- This factorization preserves the actual handler and error ordering. -/
theorem decomposition (account keyA keyB keyC programId : Ptr) :
    SourceInstructionsModel.dataChecks account keyA keyB keyC programId =
      (do
        let start ← checks account
        signerChecks account start keyA keyB keyC programId) := by
  simp only [checks,signerChecks,SourceInstructionsModel.dataChecks,data,bind_assoc,pure_bind]
  rfl

theorem data_run (s : SvmState) (account keyA keyB keyC programId : Ptr) :
    SourceInstructionsModel.dataChecks account keyA keyB keyC programId s =
      if Bounds s account then signerChecks account (metasStart s account) keyA keyB keyC programId s
      else .err Err.invalidAccountData s := by
  rw [decomposition]
  simp only [Bind.bind,SolanaM.bind,checks_run]
  by_cases valid : Bounds s account <;> simp only [valid,↓reduceIte]

end VaultV1.Proofs.SourceInstructionsData
