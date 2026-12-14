import VaultV1.Proofs.CreateAssignPayload

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

private theorem readPubkey_eq_of_32bytes {s1 s2 : SvmState} {p q : Ptr}
    (hp : p.toNat + 32 < 2 ^ 64) (hq : q.toNat + 32 < 2 ^ 64)
    (h : ∀ i < 32, s1.mem (p + UInt64.ofNat i) = s2.mem (q + UInt64.ofNat i)) :
    readPubkey s1 p = readPubkey s2 q := by
  have hGo : ∀ (n k : Nat), k + n ≤ 32 →
      memReadBytes s1.mem (p + UInt64.ofNat k) n = memReadBytes s2.mem (q + UInt64.ofNat k) n := fun n => by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k hk; unfold memReadBytes; rw [h k (by omega)]; congr 1
      have hStep : ∀ (a : Ptr), a.toNat + 32 < 2 ^ 64 → a + UInt64.ofNat k + 1 = a + UInt64.ofNat (k + 1) := fun a ha => by
        apply UInt64.toNat_inj.mp
        have h1 := u64_add_ofNat_toNat_noWrap (a := a) (k := k) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := a) (k := k + 1) (by omega)
        rw [u64_add_toNat_noWrap (by change (a + UInt64.ofNat k).toNat + 1 < 2 ^ 64; omega), h1, h2]
        change a.toNat + k + 1 = a.toNat + (k + 1)
        omega
      rw [hStep p hp, hStep q hq]; exact ih (k + 1) (by omega)
  have hEq := hGo 32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes] at hEq
  exact pubkeyToBytes_injective hEq

/-- A native snapshot copy writes exactly the source public key, independently
of overlap. Both address ranges have their ordinary no-wrap bounds. -/
theorem copy_pubkey_readback (before after : SvmState) (dst src : Ptr)
    (dstBound : dst.toNat + 32 < 2 ^ 64) (srcBound : src.toNat + 32 < 2 ^ 64)
    (memory : after.mem = memCopyBytes before.mem dst src 32) :
    readPubkey after dst = readPubkey before src := by
  apply readPubkey_eq_of_32bytes dstBound srcBound
  intro i hi
  have offset := u64_add_ofNat_toNat_noWrap (a := dst) (k := i) (by omega)
  have iNat : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have diff : dst + UInt64.ofNat i - dst = UInt64.ofNat i := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), offset, iNat]
    omega
  change after.mem (dst + UInt64.ofNat i) = before.mem (src + UInt64.ofNat i)
  rw [memory]
  unfold memCopyBytes
  rw [diff, iNat]
  simp only [hi, ↓reduceIte]

/-- The actual native Assign proposal preserves the allocated length and makes
the vault owner equal the executing program's original serialized key. These
are the initializer's two post-CPI guards, derived from actual copied bytes. -/
theorem assigned_guards (buf : Ptr) (allocated assigned : SvmState)
    (recipient system vault : AccountView) (pid : Ptr) (info : CpiAccountInfo)
    (g : InitializerGeometry buf vault recipient system pid)
    (size : allocated.readU64 (vault + 80) = 144)
    (memory : assigned.mem = assignmentProposal
      (assignmentState allocated system vault pid (buf + 8) (buf + 96)).mem info (buf + 96 + 116))
    (owner : info.ownerPtr = AccountView.ownerPtr vault) :
    assigned.readU64 (vault + 80) = 144 ∧
      readPubkey assigned (AccountView.ownerPtr vault) = readPubkey assigned pid := by
  let u := assignmentState allocated system vault pid (buf + 8) (buf + 96)
  have below := g.scratchBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  have pidAbove := g.programAbove
  have pidAfter := g.programAfterVault
  have n40 := g.vaultOffset 40 (by decide)
  have n80 := g.vaultOffset 80 (by decide)
  have n96 := g.scratchOffset 96 (by decide)
  have n212 := g.scratchOffset 212 (by decide)
  simp only [UInt64.reduceToNat] at n40 n80 n96 n212
  have scratchBound := g.scratchBound
  have adapterBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have ownerBound : (AccountView.ownerPtr vault).toNat + 32 ≤ 2 ^ 64 := by
    change (vault + 40).toNat + 32 ≤ 2 ^ 64
    rw [n40]
    omega
  have copyImage : assigned.mem = memCopyBytes u.mem (AccountView.ownerPtr vault) (buf + 96 + 116) 32 := by
    simpa only [assignmentProposal, owner] using memory
  have outsideScratch (x : Ptr) (high : ACC_MEM_LO.toNat ≤ x.toNat) : ¬ inSpan (buf + 96) 168 x := by
    change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]
    omega
  have marshalFrame (x : Ptr) (high : ACC_MEM_LO.toNat ≤ x.toNat) : u.mem x = allocated.mem x :=
    assignment_scratch_frame allocated system vault pid (buf + 8) (buf + 96) x adapterBound (outsideScratch x high)
  have copyFrame (x : Ptr) (outside : ¬ inSpan (AccountView.ownerPtr vault) 32 x) : assigned.mem x = u.mem x := by
    rw [copyImage]
    exact memCopyBytes_outside u.mem (AccountView.ownerPtr vault) (buf + 96 + 116) x 32 ownerBound outside
  have lengthEq : assigned.readU64 (vault + 80) = allocated.readU64 (vault + 80) := by
    apply readU64_eq_of_memEqRange (by rw [n80]; omega)
    intro x inside
    change (vault + 80).toNat ≤ x.toNat ∧ x.toNat < (vault + 80).toNat + 8 at inside
    rw [n80] at inside
    rw [copyFrame x (by
      change ¬ ((vault + 40).toNat ≤ x.toNat ∧ x.toNat < (vault + 40).toNat + 32)
      rw [n40]
      omega)]
    exact marshalFrame x (by omega)
  have programEq : readPubkey assigned pid = readPubkey allocated pid := by
    apply readPubkey_eq_of_memEqRange g.programBound
    intro x inside
    rw [copyFrame x (by
      change ¬ ((vault + 40).toNat ≤ x.toNat ∧ x.toNat < (vault + 40).toNat + 32)
      rw [n40]
      have lo := inside.1
      omega)]
    exact marshalFrame x (Nat.le_trans pidAbove inside.1)
  have payload := assignment_payload allocated system vault pid (buf + 8) (buf + 96)
    adapterBound g.programBound (by rw [n96]; omega)
  have copied := copy_pubkey_readback u assigned (AccountView.ownerPtr vault) (buf + 96 + 116)
    (by change (vault + 40).toNat + 32 < 2 ^ 64; rw [n40]; omega)
    (by simp only [UInt64.add_assoc, UInt64.reduceAdd, n212]; omega) copyImage
  exact ⟨lengthEq.trans size, copied.trans (payload.trans programEq.symm)⟩

end VaultV1.Proofs.Create
