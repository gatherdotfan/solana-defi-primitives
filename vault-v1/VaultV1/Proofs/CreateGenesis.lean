import VaultV1.Proofs.CreateInvoke
import VaultV1.Proofs.CreateBaseline
import VaultV1.Proofs.CreateAdmission

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Actual initializer PDA-call result. -/
def initializerPdaState (buf : Ptr) (s : SvmState) (recipient vault : AccountView) (bump : UInt8) : SvmState :=
  ((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes
    (buf + 56) (s.readBytes (AccountView.keyPtr vault) 32)

/-- The initializer's real canonical search executes successfully from valid
initial PDA inputs and pointer geometry. Its exact state and vault comparison
are derived, rather than supplied as successful syscall premises. -/
theorem initializer_pda_succeeds (buf : Ptr) (s : SvmState) (recipient vault : AccountView)
    (programId : Ptr) (bump : UInt8)
    (bound : buf.toNat + 264 < 2 ^ 64) (nonzero : buf ≠ 0)
    (aligned : (buf + 8).toNat % 8 = 0)
    (recipientNonzero : AccountView.keyPtr recipient ≠ 0) (programNonzero : programId ≠ 0)
    (sources : ∀ p, p = AccountView.keyPtr recipient ∨ p = AccountView.keyPtr vault ∨ p = programId →
      p.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint buf 264 p 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      (s.readBytes programId 32) = some (s.readBytes (AccountView.keyPtr vault) 32, bump)) :
    sysTryFindProgramAddress (buf + 8) 2 programId (buf + 56) (buf + 88)
      (seedState buf s recipient) = .ok 0 (initializerPdaState buf s recipient vault bump) ∧
    readPubkey (initializerPdaState buf s recipient vault bump) (AccountView.keyPtr vault) =
      readPubkey (initializerPdaState buf s recipient vault bump) (buf + 56) := by
  have offset (off : Ptr) (fits : off.toNat ≤ 264) : (buf + off).toNat = buf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have offsetNonzero (off : Ptr) (lo : 0 < off.toNat) (hi : off.toNat ≤ 264) : buf + off ≠ 0 := by
    intro eq
    have natEq := congrArg UInt64.toNat eq
    rw [offset off hi] at natEq
    change buf.toNat + off.toNat = 0 at natEq
    omega
  have n56 := offset 56 (by decide)
  have n88 := offset 88 (by decide)
  simp only [UInt64.reduceToNat] at n56 n88
  have smallSeparate (p : Ptr) (h : spansDisjoint buf 264 p 32) : spansDisjoint buf 40 p 32 := by
    unfold spansDisjoint at *
    simp only [UInt64.reduceToNat] at *
    omega
  have sourceR := sources _ (Or.inl rfl)
  have sourceV := sources _ (Or.inr (Or.inl rfl))
  have sourceP := sources _ (Or.inr (Or.inr rfl))
  have decoded := seed_bytes buf s recipient (by omega) sourceR.1 (smallSeparate _ sourceR.2) nonzero recipientNonzero
  have found : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      ((seedState buf s recipient).readBytes programId 32) =
        some (s.readBytes (AccountView.keyPtr vault) 32, bump) := by
    rw [seed_read_original buf s recipient programId (by omega) sourceP.1 (smallSeparate _ sourceP.2)]
    exact canonical
  obtain ⟨t, run, output, _, _, _⟩ :=
    (sysTryFindProgramAddress_spec (buf + 8) 2 programId (buf + 56) (buf + 88) (seedState buf s recipient)).2
      _ programNonzero (by decide) (Or.inr ⟨offsetNonzero 8 (by decide) (by decide), aligned⟩) decoded |>.2
      _ bump (by decide) (offsetNonzero 56 (by decide) (by decide)) (offsetNonzero 88 (by decide) (by decide))
      (Or.inr (by rw [n56, n88]; omega)) found (by rw [n56]; omega)
  obtain ⟨bytes, digest, otherBump, decoded', found', stateEq⟩ := pda_success_witness run
  have bytesEq : bytes = namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32 :=
    Option.some.inj (decoded'.symm.trans decoded)
  subst bytes
  have resultEq := Option.some.inj (found'.symm.trans found)
  have digestEq := (Prod.mk.inj resultEq).1
  have bumpEq := (Prod.mk.inj resultEq).2
  subst digest otherBump
  have tEq : t = initializerPdaState buf s recipient vault bump := stateEq
  rw [tEq] at run output
  refine ⟨run, ?_⟩
  have length := (tryFindPda_some_spec _ _ canonical).2.2.2.1
  have original := pda_result_preserves_bytes buf s recipient (s.readBytes (AccountView.keyPtr vault) 32)
    bump (AccountView.keyPtr vault) length bound sourceV.1 sourceV.2
  apply pubkeyToBytes_injective
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
  change (initializerPdaState buf s recipient vault bump).readBytes (AccountView.keyPtr vault) 32 =
    (initializerPdaState buf s recipient vault bump).readBytes (buf + 56) 32
  exact original.trans output.symm

end VaultV1.Proofs.Create
