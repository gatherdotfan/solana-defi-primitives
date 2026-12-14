import VaultV1.Proofs.SourceLinkedCpiInput
import VaultV1.Proofs.MachineHelperBounds

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineLinkedAccessFrontier
open ArtifactMachine

def remaining (name : String) : Prop :=
  name = "LeanSVM.AccountView.nextCursor" ∨
  name = "LeanSVM.pubkeyEq" ∨
  name = "LeanSVM.pubkeyCopy" ∨
  name = "LeanSVM.CPI.zeroWords"

def remainingNames : List String :=
  ["LeanSVM.AccountView.nextCursor", "LeanSVM.pubkeyEq",
   "LeanSVM.pubkeyCopy", "LeanSVM.CPI.zeroWords"]

noncomputable def remainingCount : Nat := program.helpers.toList.foldl
  (fun total f => if remainingNames.contains f.name then
    total + f.blocks.toList.foldl
      (fun n b => n + (b.stmts.toList.filter MachineHelperBounds.ordinaryAccess).length) 0
    else total) 0

/-- Exactly 19 ordinary helper sites remain after the checked writeAccountInfo
branch. This is a kernel check against the actual optimized program. -/
theorem remaining_count : remainingCount = 19 := by decide +kernel

/-- Every reached ordinary statement on bounded linked-CPI input is spill-safe
except for the four named helpers whose call-argument provenance is still open.
The entry and writeAccountInfo helper branches have no supplied pointer facts. -/
theorem reached_access_or_remaining (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {st : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId handler linked)
      f fc depth saved (.stmts (st :: rest)) ir env) :
    remaining f.name ∨
      stmtMemDisjointFromSpills
        (SourceLinkedCpiInput.observed c metas signers ix programId handler linked).privateRegion
        ir st := by
  let x := SourceLinkedCpiInput.observed c metas signers ix programId handler linked
  rcases MachineReach.shape reach with ⟨entry, _, dZero, _, _⟩ |
    ⟨helper, _, dOne, _, _, _⟩
  · subst f
    subst depth
    exact Or.inr (SourceLinkedCpiInput.entry_access c metas signers ix programId
      handler linked bounds bounded reach)
  · subst depth
    by_cases write : f.name = MachineWriteInfoHelper.writeName
    · exact Or.inr (SourceLinkedCpiInput.write_info_access c metas signers ix
        programId handler linked reach write)
    by_cases cursor : f.name = "LeanSVM.AccountView.nextCursor"
    · exact Or.inl (Or.inl cursor)
    by_cases equal : f.name = "LeanSVM.pubkeyEq"
    · exact Or.inl (Or.inr (Or.inl equal))
    by_cases copy : f.name = "LeanSVM.pubkeyCopy"
    · exact Or.inl (Or.inr (Or.inr (Or.inl copy)))
    by_cases zero : f.name = "LeanSVM.CPI.zeroWords"
    · exact Or.inl (Or.inr (Or.inr (Or.inr zero)))
    apply Or.inr
    have writeNe : f.name ≠ "LeanSVM.CPI.writeAccountInfo" := by
      simpa [MachineWriteInfoHelper.writeName] using write
    have widthZero (base : VReg) : MachineHelperBounds.width f base = 0 := by
      simp [MachineHelperBounds.width, cursor, equal, copy, zero, writeNe,
        beq_iff_eq]
    obtain ⟨b, bmem, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
    have smem : st ∈ b.stmts.toList := by rw [equation]; simp
    have fit := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp MachineHelperBounds.checked f helper) b bmem) st smem
    apply MachineHelperBounds.site_safe f ir st fit x.privateRegion
    · intro base
      rw [widthZero]
      intro a inside
      change (ir.vregs base).toNat ≤ a.toNat ∧
        a.toNat < (ir.vregs base).toNat at inside
      omega
    · intro base
      rw [widthZero]
      exact Nat.le_of_lt (ir.vregs base).toNat_lt

end VaultV1.Proofs.MachineLinkedAccessFrontier
