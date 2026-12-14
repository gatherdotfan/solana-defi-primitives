import VaultV1.Proofs.MachineCpiSite
open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.MachineCpiPremises
open Create

/-- Actual signing preparation preserves the original authenticated System key. -/
theorem signing_system (buf vault recipient system pid : Ptr) (s : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid) (pin : SystemKey s system) :
    SystemKey (signingState buf s recipient digest bump) system := by
  rw [systemKey_iff_zero] at pin ⊢
  rw [account_key_frame g.systemAbove g.systemBound
    (signing_account_frame buf s recipient digest bump length g.scratchBound g.scratchBelow)]
  exact pin

/-- Native Allocate cannot change the authenticated System account key.
The original key is obtained from the adapter's real pre-call guard. -/
theorem allocated_system (buf vault recipient system pid : Ptr) (s allocated : SvmState)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96) s = .ok () allocated) :
    SystemKey allocated system := by
  have pin := ((allocate_ok_iff ..).mp run).1
  rw [systemKey_iff_zero] at pin ⊢
  have b96 : (buf + 96).toNat = buf.toNat + 96 := g.scratchOffset 96 (by decide)
  have v80 : (vault + 80).toNat = vault.toNat + 80 := g.vaultOffset 80 (by decide)
  have v88 : (vault + 88).toNat = vault.toNat + 88 := g.vaultOffset 88 (by decide)
  have bound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [b96]; have := g.scratchBound; omega
  have separate : spansDisjoint (buf + 96) 168 (AccountView.keyPtr system) 32 := by
    change (buf + 96).toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨ _
    rw [b96]; have := g.scratchBelow; have := g.systemAbove; exact Or.inl (by omega)
  have same : readPubkey allocated (AccountView.keyPtr system) = readPubkey s (AccountView.keyPtr system) := by
    apply readPubkey_eq_of_memEqRange g.systemBound
    intro x inside
    have afterVault := g.systemAfterVault
    have below := g.scratchBelow
    have above := g.systemAbove
    apply allocate_native_frame native bound g.systemBound separate g.init.lengthBound
      (Nat.le_of_lt g.init.dataBound) run x
    · change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
      rw [b96]; have := inside.1; omega
    · change ¬ ((vault + 72 + 8).toNat ≤ x.toNat ∧ x.toNat < (vault + 72 + 8).toNat + 8)
      simp only [UInt64.add_assoc, UInt64.reduceAdd, v80]; have := inside.1; omega
    · change ¬ ((vault + 88).toNat ≤ x.toNat ∧ x.toNat < (vault + 88).toNat + 144)
      rw [v88]; have := inside.1; omega
  exact same.trans pin

/-- Any successful real native Allocate call with the actual fixed wire image
has exactly the native allocation proposal after runtime writeback. Signer,
writable, owner and empty-account conditions are consequences of execution. -/
theorem allocation_memory (s allocated : SvmState) (buffer : Ptr) (info : CpiAccountInfo)
    (native : s.cpiHandler = defaultCpiHandler)
    (system : isSystemProgInv s.mem (invocation s buffer))
    (length : (invocation s buffer).dataLen = 12)
    (opcode : memReadU32 s.mem (invocation s buffer).dataPtr = 8)
    (size : memReadU64 s.mem ((invocation s buffer).dataPtr + 4) = 144)
    (infos : (invocation s buffer).infos = [info]) (g : AllocateGeometry info)
    (run : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 s = .ok 0 allocated) :
    allocated.mem = allocationProposal s.mem info := by
  obtain ⟨_, _, _, proposed, call, _, _, _, _, memory, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ run
  rw [native] at call
  have effects := defaultCpiHandler_systemAllocate_frame_ok s.mem proposed (invocation s buffer) info []
    system (by rw [length]; exact UInt64.le_refl _) opcode infos g.infoBound g.lengthBound
    (by rw [size]; exact g.dataBound) call
  dsimp only at effects
  rw [size] at effects
  obtain ⟨signer, writable, empty, owner, _, budget, _, _⟩ := effects
  have exactProposal := native_allocate_succeeds s.mem (invocation s buffer) info []
    system length opcode infos signer writable empty owner size budget
  have propEq : proposed = allocationProposal s.mem info := congrArg Prod.snd (call.symm.trans exactProposal)
  have metaWrite := cpiMetaAllowsWrite_of_calleeWritable s.mem (invocation s buffer) 0 info writable
  have owned : memEq32 s.mem info.ownerPtr (invocation s buffer).progKeyPtr = true := by
    apply (memEq32_iff_readPubkey s _ _).mpr
    exact ((memIsZero32_iff_readPubkey s _).mp owner).trans
      ((memIsZero32_iff_readPubkey s _).mp system).symm
  apply funext
  intro x
  rw [memory x, propEq]
  exact allocation_writeback_exact s.mem (invocation s buffer) info infos _ g empty metaWrite owned x

/-- Assign's length premise is a derived exact post-Allocate fact, independent
of any assumed post-state invariant or desired successful Assign conclusion. -/
theorem allocated_length (buf vault recipient system pid : Ptr) (s allocated : SvmState)
    (g : InitializerGeometry buf vault recipient system pid)
    (native : s.cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96) s = .ok () allocated) :
    allocated.readU64 (vault + ABI.accDataLenOffset) = 144 := by
  let buffer := buf + 96
  let u := allocationState s system vault (buf + 8) buffer
  obtain ⟨pin, call⟩ := (allocate_ok_iff ..).mp run
  have b96 : buffer.toNat = buf.toNat + 96 := g.scratchOffset 96 (by decide)
  have bound : buffer.toNat + 168 < 2 ^ 64 := by rw [b96]; have := g.scratchBound; omega
  have separate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32 := by
    change buffer.toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨ _
    rw [b96]; have := g.scratchBelow; have := g.systemAbove; exact Or.inl (by omega)
  obtain ⟨len, _, op, size, info, infos, ip, lam, dat⟩ := allocation_wire s system vault (buf + 8) buffer bound
  have geom := (allocation_execution_geometry g info ip lam dat).toAllocateGeometry
  have memory := allocation_memory u allocated buffer info native
    (allocation_is_system s system vault (buf + 8) buffer bound g.systemBound separate pin)
    len op size infos geom call
  have result := (allocation_proposal_lengths u.mem info geom).2
  rw [← memory, lam, memReadU64_eq_readU64] at result
  simpa only [ABI.accLamportsOffset, ABI.accDataLenOffset, UInt64.add_assoc, UInt64.reduceAdd] using result

end VaultV1.Proofs.MachineCpiPremises
