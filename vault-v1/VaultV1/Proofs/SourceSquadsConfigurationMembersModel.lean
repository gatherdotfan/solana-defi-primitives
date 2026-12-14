import VaultV1.Proofs.SourceSquadsModel
open LeanSVM LeanSVM.Verify VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersModel
open SourceSquadsModel
theorem model_good (s : SvmState) (data length bump keyA keyB keyC : Ptr)
    (enough : length >= bump + 5 + 99)
    (count : s.readU32 (data + (bump + 1)) = 3)
    (ab : readPubkey s keyA ≠ readPubkey s keyB)
    (ac : readPubkey s keyA ≠ readPubkey s keyC)
    (bc : readPubkey s keyB ≠ readPubkey s keyC)
    (a : readPubkey s (data + (bump + 5)) = readPubkey s keyA)
    (b : readPubkey s (data + (bump + 5) + 33) = readPubkey s keyB)
    (c : readPubkey s (data + (bump + 5) + 66) = readPubkey s keyC) :
    members data length bump keyA keyB keyC s = .ok () s := by
  simp [members_run,enough,count,ab,ac,bc,a,b,c]
end VaultV1.Proofs.SourceSquadsConfigurationMembersModel
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersModel
open SourceSquadsModel
theorem model_bad_distinct (s : SvmState) (data length bump keyA keyB keyC : Ptr)
    (enough : length >= bump + 5 + 99)
    (count : s.readU32 (data + (bump + 1)) = 3)
    (bad : readPubkey s keyA = readPubkey s keyB ∨
      readPubkey s keyA = readPubkey s keyC ∨
      readPubkey s keyB = readPubkey s keyC) :
    members data length bump keyA keyB keyC s = .err Err.invalidAccountData s := by
  rcases bad with ab | ac | bc
  · simp [members_run,enough,count,ab]
  · simp [members_run,enough,count,ac]
  · simp [members_run,enough,count,bc]
end VaultV1.Proofs.SourceSquadsConfigurationMembersModel
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersModel
open SourceSquadsModel
theorem model_bad_keys (s : SvmState) (data length bump keyA keyB keyC : Ptr)
    (enough : length >= bump + 5 + 99)
    (count : s.readU32 (data + (bump + 1)) = 3)
    (ab : readPubkey s keyA ≠ readPubkey s keyB)
    (ac : readPubkey s keyA ≠ readPubkey s keyC)
    (bc : readPubkey s keyB ≠ readPubkey s keyC)
    (bad : readPubkey s (data + (bump + 5)) ≠ readPubkey s keyA ∨
      readPubkey s (data + (bump + 5) + 33) ≠ readPubkey s keyB ∨
      readPubkey s (data + (bump + 5) + 66) ≠ readPubkey s keyC) :
    members data length bump keyA keyB keyC s = .err Err.invalidAccountData s := by
  rcases bad with a | b | c
  · simp [members_run,enough,count,ab,ac,bc,a]
  · simp [members_run,enough,count,ab,ac,bc,b]
  · simp [members_run,enough,count,ab,ac,bc,c]
end VaultV1.Proofs.SourceSquadsConfigurationMembersModel
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersModel
open SourceSquadsModel
theorem model_bad_prefix (s : SvmState) (data length bump keyA keyB keyC : Ptr)
    (bad : ¬ length >= bump + 5 + 99 ∨ s.readU32 (data + (bump + 1)) ≠ 3) :
    members data length bump keyA keyB keyC s = .err Err.invalidAccountData s := by
  rcases bad with h | h
  · simp [members_run,h]
  · simp [members_run,h]
end VaultV1.Proofs.SourceSquadsConfigurationMembersModel
