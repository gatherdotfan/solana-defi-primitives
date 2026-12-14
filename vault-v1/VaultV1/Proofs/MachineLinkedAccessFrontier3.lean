import VaultV1.Proofs.MachineLinkedAccessFrontier2
import VaultV1.Proofs.MachineLinkedZeroWordsAccess

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineLinkedAccessFrontier3
open ArtifactMachine

def remaining (name : String) : Prop :=
  name = "LeanSVM.pubkeyEq" ∨ name = "LeanSVM.pubkeyCopy"

def remainingNames : List String :=
  ["LeanSVM.pubkeyEq", "LeanSVM.pubkeyCopy"]

noncomputable def remainingCount : Nat := program.helpers.toList.foldl
  (fun total f => if remainingNames.contains f.name then
    total + f.blocks.toList.foldl
      (fun n b => n + (b.stmts.toList.filter MachineHelperBounds.ordinaryAccess).length) 0
    else total) 0

/-- Sixteen ordinary helper sites remain: eight in each key helper. The
zeroWords store and both cursor loads are now proved over reached execution. -/
theorem remaining_count : remainingCount = 16 := by decide +kernel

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
  rcases MachineLinkedAccessFrontier2.reached_access_or_remaining c metas signers ix
    programId handler linked bounds bounded reach with old | safe
  · rcases old with equal | copy | zero
    · exact Or.inl (Or.inl equal)
    · exact Or.inl (Or.inr copy)
    · exact Or.inr (MachineLinkedZeroWordsAccess.reached_access c metas signers ix
        programId handler linked bounds bounded reach zero)
  · exact Or.inr safe

end VaultV1.Proofs.MachineLinkedAccessFrontier3
