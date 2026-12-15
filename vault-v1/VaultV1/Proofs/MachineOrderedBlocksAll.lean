import VaultV1.Proofs.MachineOrderedBlockChunk
import VaultV1.Proofs.MachineOrderedBlockChunk40
import VaultV1.Proofs.MachineOrderedBlockChunk80
import VaultV1.Proofs.MachineOrderedBlockChunk120
import VaultV1.Proofs.MachineOrderedBlockChunk160
open LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineOrderedBlocksAll
open ArtifactMachine

private theorem all_split {α : Type} (xs : List α) (f : α → Bool) (k : Nat)
    (head : (xs.take k).all f = true) (tail : (xs.drop k).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop k xs]
  simpa only [List.all_append, Bool.and_eq_true] using And.intro head tail

theorem checked : entryCert.alloc.orderedBlocks.toList.all
    (checkBlockWithCalls program entryCert) = true := by
  let xs := entryCert.alloc.orderedBlocks.toList
  let f := checkBlockWithCalls program entryCert
  have h170 : (xs.drop 170).all f = true := by
    have len : (xs.drop 170).length ≤ 9 := by
      simp [xs, MachineOrderedBlockChunk160.block_count]
    have h : ((xs.drop 170).take 9).all f = true :=
      MachineOrderedBlockChunk160.block_170_178
    rw [List.take_of_length_le len] at h
    exact h
  have h160 : (xs.drop 160).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk160.block_160_169
    · simpa only [List.drop_drop, Nat.add_comm] using h170
  have h150 : (xs.drop 150).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk120.block_150_159
    · simpa only [List.drop_drop, Nat.add_comm] using h160
  have h140 : (xs.drop 140).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk120.block_140_149
    · simpa only [List.drop_drop, Nat.add_comm] using h150
  have h130 : (xs.drop 130).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk120.block_130_139
    · simpa only [List.drop_drop, Nat.add_comm] using h140
  have h120 : (xs.drop 120).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk120.block_120_129
    · simpa only [List.drop_drop, Nat.add_comm] using h130
  have h110 : (xs.drop 110).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk80.block_110_119
    · simpa only [List.drop_drop, Nat.add_comm] using h120
  have h100 : (xs.drop 100).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk80.block_100_109
    · simpa only [List.drop_drop, Nat.add_comm] using h110
  have h90 : (xs.drop 90).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk80.block_90_99
    · simpa only [List.drop_drop, Nat.add_comm] using h100
  have h80 : (xs.drop 80).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk80.block_80_89
    · simpa only [List.drop_drop, Nat.add_comm] using h90
  have h70 : (xs.drop 70).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk40.block_70_79
    · simpa only [List.drop_drop, Nat.add_comm] using h80
  have h60 : (xs.drop 60).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk40.block_60_69
    · simpa only [List.drop_drop, Nat.add_comm] using h70
  have h50 : (xs.drop 50).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk40.block_50_59
    · simpa only [List.drop_drop, Nat.add_comm] using h60
  have h40 : (xs.drop 40).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk40.block_40_49
    · simpa only [List.drop_drop, Nat.add_comm] using h50
  have h30 : (xs.drop 30).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk.block_30_39
    · simpa only [List.drop_drop, Nat.add_comm] using h40
  have h20 : (xs.drop 20).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk.block_20_29
    · simpa only [List.drop_drop, Nat.add_comm] using h30
  have h10 : (xs.drop 10).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk.block_10_19
    · simpa only [List.drop_drop, Nat.add_comm] using h20
  have h0 : (xs.drop 0).all f = true := by
    apply all_split (k := 10)
    · exact MachineOrderedBlockChunk.block_0_9
    · simpa only [List.drop_drop, Nat.add_comm] using h10
  simpa only [List.drop_zero] using h0
end VaultV1.Proofs.MachineOrderedBlocksAll
