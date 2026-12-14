import VaultV1.Proofs.CreateAdmission

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

private theorem assignment_invocation_signed (s : SvmState) (buffer key : Ptr)
    (h : cpiSignedBySeeds s.mem s.callerProgramId key (buffer + 152) 1 = true) :
    cpiSignedBySeeds s.mem (invocation s buffer).callerProgramId key
      (invocation s buffer).seedsPtr (invocation s buffer).seedsLen = true := h

/-- Actual Assign marshalling derives native account/privilege admission from
runtime slot provenance and its PDA signer. This is a compositional helper:
the signed-seed premise must be discharged from canonical original inputs. -/
theorem assignment_admission (s : SvmState) (system vault programId seeds buffer : Ptr)
    (originalSigner : Bool) (bound : buffer.toNat + 168 < 2 ^ 64)
    (accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset)
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true))
    (signed : let u := assignmentState s system vault programId seeds buffer
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr vault) (buffer + 152) 1 = true) :
    let u := assignmentState s system vault programId seeds buffer
    let inv := invocation u buffer
    cpiAccountInfosValid inv = true ∧ cpiPrivilegesValid u.mem inv = true ∧
    ∃ info, inv.infos = [info] ∧
      cpiCalleeIsSigner u.mem inv 0 info = true ∧ cpiCalleeIsWritable u.mem inv 0 info = true := by
  let u := assignmentState s system vault programId seeds buffer
  let inv := invocation u buffer
  obtain ⟨ptr, count, metas, info, infos, key, lam, dat, own⟩ :=
    marshaled_accounts (copied ((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 1)
      (buffer + 112 + 4) programId) system vault buffer 36 bound
  change inv.metasPtr = buffer + 40 at ptr
  have nonzero (off : UInt64) (positive : 0 < off.toNat) (fits : off.toNat ≤ 168) : buffer + off ≠ 0 := by
    have natOff : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    intro eq
    have eqNat := congrArg UInt64.toNat eq
    rw [natOff] at eqNat
    change buffer.toNat + off.toNat = 0 at eqNat
    omega
  have slots : inv.callerSlotPrivileges = s.callerSlotPrivileges := by
    unfold inv u assignmentState copied
    rfl
  have slotInfo : inv.callerSlotPrivileges info.lamportsPtr = some (originalSigner, true) := by
    rw [slots, lam]
    exact slot
  have pinned := vault_info_pinned info vault key lam dat own accountMemory
  have seedCount : inv.seedsLen = 1 := rfl
  have seedNonzero : inv.seedsPtr ≠ 0 := nonzero 152 (by decide) (by decide)
  have authenticated := assignment_invocation_signed u buffer (AccountView.keyPtr vault) signed
  have admitted := single_account_admission u.mem inv info (AccountView.keyPtr vault) originalSigner
    infos key pinned slotInfo count (by rw [ptr]; exact nonzero 40 (by decide) (by decide))
    metas seedCount seedNonzero authenticated
  exact ⟨admitted.1, admitted.2.1, info, infos, admitted.2.2⟩

end VaultV1.Proofs.Create
