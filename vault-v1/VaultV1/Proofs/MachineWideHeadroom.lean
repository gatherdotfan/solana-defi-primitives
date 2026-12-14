import VaultV1.Proofs.MachineScalarSites
import LeanSVM.Verify.ChainLiveness
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineWideHeadroom

/-- Room for every u16-derived instruction offset above the original serialized slots, derived from actual
account sizes. It does not assert that a duplicate slot has a full header. -/
def Headroom (input : Ptr) (specs : List SerializedAccSpec) : Prop :=
  input.toNat + 8 + totalAccsBytes specs + 262144 < 2 ^ 64

theorem slot_byte {s input specs ixLen} (layout : ValidSerializedInput s input specs ixLen)
    (headroom : Headroom input specs) {i : Nat} (inside : i ≤ specs.length)
    {n : Nat} (offset : n < 262144) :
    ACC_MEM_LO.toNat ≤ (accPtr input specs i + UInt64.ofNat n).toNat := by
  have ptr := layout.accPtr_toNat inside
  have bound := accOffsetNat_le_total inside
  have above := layout.aboveAccLo
  unfold Headroom at headroom
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Bounded authoritative accounts and the actual transaction account limit
imply the required room for the SDK serializer. This is stronger than its
minimal no-wrap predicate and is not assumed from static pointer names. -/
theorem authentic (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (bounded : ChainDataBounded c) (count : metas.length ≤ MAX_TX_ACCOUNTS) :
    Headroom ACC_MEM_LO (txAccSpecs c metas signers) := by
  have each : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro k
    unfold Chain.acctOrEmpty
    cases found : c.accts k with
    | none => exact Nat.zero_le _
    | some a => exact bounded k a found
  have totalCons : ∀ sp rest, totalAccsBytes (sp :: rest) = sp.stride.toNat + totalAccsBytes rest := fun _ _ => rfl
  have maxData : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl
  have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have totalBound : ∀ (seen : List Pubkey) (ms : List TxAccMeta),
      totalAccsBytes (txAccSpecsAux c metas signers seen ms) ≤
        ms.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) := by
    intro seen ms
    induction ms generalizing seen with
    | nil => simp [txAccSpecsAux, totalAccsBytes, accOffsetNat]
    | cons m rest ih =>
      unfold txAccSpecsAux
      dsimp only
      rw [totalCons, List.length_cons, Nat.succ_mul]
      have tail := ih (m.key :: seen)
      cases findKeyIdx m.key seen.reverse with
      | some _ =>
        change (8 : UInt64).toNat + _ ≤ _
        have eight : (8 : UInt64).toNat = 8 := rfl
        rw [maxData, round] at tail ⊢
        omega
      | none =>
        have size := each m.key
        have dataLen : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [maxData] at size; omega)]
        have stride := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size)
          (by rw [dataLen, round]; rw [maxData] at size; omega)).2
        rw [dataLen] at stride
        change (((UInt64.ofNat (c.acctOrEmpty m.key).data.size) + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + _ ≤ _
        omega
  have total := totalBound [] metas
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have maxCount : MAX_TX_ACCOUNTS = 255 := rfl
  have product : metas.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) ≤
      255 * (10 * 1024 * 1024 + 10343) := by
    rw [maxData, round]
    exact Nat.mul_le_mul_right _ (by rw [maxCount] at count; exact count)
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecsAux c metas signers [] metas) + 262144 < 2 ^ 64
  rw [lo]
  omega

end VaultV1.Proofs.MachineWideHeadroom
