import VaultV1.Proofs.MachineSyscallInventory

open LeanSVM LeanSVM.Compiler
namespace VaultV1.Proofs.MachineRentRegisterStatic
open ArtifactMachine

/-- Source locations in the actual optimized entry that define the Rent
output-pointer register. The definition is kept noncomputable because Lean's
native code generator cannot compile the very large reified Program literal;
the equality below is checked by the kernel. -/
noncomputable def definitions : List (BlockId × Stmt) :=
  program.entry.blocks.toList.flatMap fun b =>
    b.stmts.toList.filterMap fun s =>
      if s.defReg? == some 2 then some (b.id, s) else none

theorem only_definition : definitions = [(0, .stackAddr 2 (-448))] := by
  decide +kernel

theorem other_statement_preserves (b : Block) (bMember : b ∈ program.entry.blocks.toList)
    (s : Stmt) (sMember : s ∈ b.stmts.toList)
    (different : s ≠ .stackAddr 2 (-448)) : s.defReg? ≠ some 2 := by
  intro defines
  have site : (b.id, s) ∈ definitions := by
    unfold definitions
    apply List.mem_flatMap.mpr
    refine ⟨b, bMember, ?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨s, sMember, by simp [defines]⟩
  rw [only_definition] at site
  simp at site
  exact different site.2

/-- No block parameter overwrites the register after its first definition. -/
theorem no_block_parameter :
    program.entry.blocks.toList.all (fun b => !b.params.contains 2) = true := by
  decide +kernel

theorem block_parameter_absent (b : Block) (member : b ∈ program.entry.blocks.toList) :
    2 ∉ b.params.toList := by
  have checked := List.all_eq_true.mp no_block_parameter b member
  simpa using checked

/-- The unique definition is the very first statement of the entry block. -/
theorem initial_definition :
    (program.entry.blocks[0]!).id = 0 ∧
    (program.entry.blocks[0]!).stmts.toList.head? = some (.stackAddr 2 (-448)) := by
  decide +kernel

/-- Block IDs in the actual optimized entry are unique; this lets a reached
block with ID zero be identified without unfolding the entire program. -/
theorem unique_block_ids :
    (program.entry.blocks.toList.map Block.id).Nodup := by
  decide +kernel

private theorem unique_id_in_list (blocks : List Block)
    (unique : (blocks.map Block.id).Nodup) (b c : Block)
    (bMember : b ∈ blocks) (cMember : c ∈ blocks) (same : b.id = c.id) : b = c := by
  induction blocks with
  | nil => simp at bMember
  | cons head rest ih =>
    have separated : head.id ∉ rest.map Block.id := (List.nodup_cons.mp unique).1
    have tailUnique : (rest.map Block.id).Nodup := (List.nodup_cons.mp unique).2
    rcases List.mem_cons.mp bMember with rfl | bTail
    · rcases List.mem_cons.mp cMember with rfl | cTail
      · rfl
      · exact False.elim (separated (same ▸ List.mem_map_of_mem cTail))
    · rcases List.mem_cons.mp cMember with rfl | cTail
      · exact False.elim (separated (same.symm ▸ List.mem_map_of_mem bTail))
      · exact ih tailUnique bTail cTail

theorem same_block_id (b c : Block)
    (bMember : b ∈ program.entry.blocks.toList)
    (cMember : c ∈ program.entry.blocks.toList) (same : b.id = c.id) : b = c :=
  unique_id_in_list _ unique_block_ids b c bMember cMember same

theorem found_zero_is_first (b : Block)
    (found : findBlock? program.entry.blocks.toList 0 = some b) :
    b = program.entry.blocks[0]! := by
  have size : 0 < program.entry.blocks.size := by decide +kernel
  have firstMember : program.entry.blocks[0]! ∈ program.entry.blocks.toList := by
    rw [getElem!_pos program.entry.blocks 0 size]
    exact Array.getElem_mem_toList size
  have bMember : b ∈ program.entry.blocks.toList := List.mem_of_find?_eq_some found
  have bid : b.id = 0 := by
    have filtered : (b.id == 0) = true := by
      apply List.find?_some (p := fun block : Block => block.id == 0)
      exact found
    simpa using filtered
  exact same_block_id b _ bMember firstMember (bid.trans initial_definition.1.symm)

/-- After the first statement of block zero, no entry statement defines the
Rent pointer register. This includes call and syscall return destinations. -/
theorem all_following_preserve :
    program.entry.blocks.toList.all (fun b =>
      (if b.id == 0 then b.stmts.toList.drop 1 else b.stmts.toList).all
        (fun s => s.defReg? != some 2)) = true := by
  decide +kernel

theorem other_block_preserves (b : Block) (member : b ∈ program.entry.blocks.toList)
    (notZero : b.id ≠ 0) (s : Stmt) (statement : s ∈ b.stmts.toList) :
    s.defReg? ≠ some 2 := by
  have checked := List.all_eq_true.mp all_following_preserve b member
  have ordinary : b.stmts.toList.all (fun s => s.defReg? != some 2) = true := by
    simpa [notZero] using checked
  have hs := List.all_eq_true.mp ordinary s statement
  simpa using hs

theorem first_block_tail_preserves (b : Block) (member : b ∈ program.entry.blocks.toList)
    (zero : b.id = 0) (s : Stmt) (statement : s ∈ b.stmts.toList.drop 1) :
    s.defReg? ≠ some 2 := by
  have checked := List.all_eq_true.mp all_following_preserve b member
  have tail : (b.stmts.toList.drop 1).all (fun s => s.defReg? != some 2) = true := by
    simpa [zero] using checked
  have hs := List.all_eq_true.mp tail s statement
  simpa using hs

theorem found_zero_statements (b : Block)
    (found : findBlock? program.entry.blocks.toList 0 = some b) :
    ∃ rest, b.stmts.toList = .stackAddr 2 (-448) :: rest ∧
      ∀ s ∈ rest, s.defReg? ≠ some 2 := by
  have member : b ∈ program.entry.blocks.toList := List.mem_of_find?_eq_some found
  have bEq := found_zero_is_first b found
  have zero : b.id = 0 := by rw [bEq]; exact initial_definition.1
  have head : b.stmts.toList.head? = some (.stackAddr 2 (-448)) := by
    rw [bEq]
    exact initial_definition.2
  cases h : b.stmts.toList with
  | nil => simp [h] at head
  | cons s rest =>
    have first : s = .stackAddr 2 (-448) := by simpa [h] using head
    subst s
    refine ⟨rest, rfl, ?_⟩
    intro stmt statement
    exact first_block_tail_preserves b member zero stmt (by simpa [h] using statement)

end VaultV1.Proofs.MachineRentRegisterStatic
