import VaultV1.Proofs.CreateAssignBase

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The actual Assign payload contains the original program identifier. -/
theorem assignment_payload (s : SvmState) (system vault pid seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (pidBound : pid.toNat + 32 ≤ 2 ^ 64)
    (separate : buffer.toNat + 168 ≤ pid.toNat) :
    readPubkey (assignmentState s system vault pid seeds buffer) (buffer + 116) = readPubkey s pid := by
  let s0 := signerState s buffer seeds
  let s1 := s0.writeU32 (buffer + 112) 1
  let s2 := copied s1 (buffer + 116) pid
  let s3 := metaState s2 buffer vault
  let s4 := infoState s3 buffer vault
  let u := instructionState s4 buffer system 36
  have offset (k : Ptr) (fits : k.toNat ≤ 168) : (buffer + k).toNat = buffer.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have n40 := offset 40 (by decide)
  have n56 := offset 56 (by decide)
  have n112 := offset 112 (by decide)
  have n116 := offset 116 (by decide)
  have n152 := offset 152 (by decide)
  have n160 := offset 160 (by decide)
  simp only [UInt64.reduceToNat] at n40 n56 n112 n116 n152 n160
  have pidSame : readPubkey s1 pid = readPubkey s pid := by
    apply readPubkey_eq_of_memEqRange pidBound
    intro x inside
    have high : buffer.toNat + 168 ≤ x.toNat := Nat.le_trans separate inside.1
    change (s1.mem x) = s.mem x
    dsimp only [s1, s0, signerState]
    rw [mem_writeU32_outside _ (buffer + 112) x 1 (by rw [n112]; omega)
      (by change ¬ ((buffer + 112).toNat ≤ x.toNat ∧ x.toNat < (buffer + 112).toNat + 4); rw [n112]; omega)]
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [mem_writeU64_outside_span _ (buffer + 160) x 3 (by rw [n160]; omega)
      (by change ¬ ((buffer + 160).toNat ≤ x.toNat ∧ x.toNat < (buffer + 160).toNat + 8); rw [n160]; omega),
      mem_writeU64_outside_span _ (buffer + 152) x seeds (by rw [n152]; omega)
      (by change ¬ ((buffer + 152).toNat ≤ x.toNat ∧ x.toNat < (buffer + 152).toNat + 8); rw [n152]; omega)]
  have dstBound : (buffer + 116).toNat + 32 ≤ 2 ^ 64 := by rw [n116]; omega
  have copiedEq := (pubkeyCopy_ok_iff (buffer + 116) pid s1 s2
    (Or.inl (by simp only [UInt64.reduceToNat, n116]; omega)) dstBound pidBound).mp (copy_run s1 _ _)
  have result : readPubkey s2 (buffer + 116) = readPubkey s pid := by
    rw [copiedEq, readPubkey_writePubkey_same _ _ _ dstBound, pidSame]
  have metaRun : writeMeta (buffer + 40) vault 1 1 s2 = .ok () s3 := rfl
  have infoRun : writeAccountInfo (buffer + 56) vault s3 = .ok () s4 := rfl
  have ixRun : writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 (buffer + 112) 36 s4 = .ok () u := rfl
  have metaFrame := (WritesWithin.cpiWriteMeta (buffer + 40) vault 1 1 (by rw [n40]; omega)) s2 () s3 metaRun
  have infoFrame := (WritesWithin.cpiWriteAccountInfo (buffer + 56) vault (by rw [n56]; omega)) s3 () s4 infoRun
  have ixFrame := (WritesWithin.cpiWriteInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) 36 (by omega)) s4 () u ixRun
  have same : readPubkey u (buffer + 116) = readPubkey s2 (buffer + 116) := by
    apply readPubkey_eq_of_memEqRange dstBound
    intro x inside
    change (buffer + 116).toNat ≤ x.toNat ∧ x.toNat < (buffer + 116).toNat + 32 at inside
    rw [n116] at inside
    rw [ixFrame x (by change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40); omega),
      infoFrame x (by change ¬ ((buffer + 56).toNat ≤ x.toNat ∧ x.toNat < (buffer + 56).toNat + 51); rw [n56]; omega),
      metaFrame x (by change ¬ ((buffer + 40).toNat ≤ x.toNat ∧ x.toNat < (buffer + 40).toNat + 10); rw [n40]; omega)]
  have stateEq : assignmentState s system vault pid seeds buffer = u := by
    simp only [assignmentState, UInt64.add_zero, UInt64.add_assoc, UInt64.reduceAdd]
    rfl
  rw [stateEq, same, result]

end VaultV1.Proofs.Create
