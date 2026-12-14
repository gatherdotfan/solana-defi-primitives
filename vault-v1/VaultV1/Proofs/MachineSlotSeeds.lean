import VaultV1.Proofs.MachineCursorChain
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSlotSeeds
open ArtifactMachine MachineCursorChain

def slotIndex : VReg → Nat
  | 34 | 171 => 1
  | 35 | 172 => 2
  | 173 => 3
  | 174 => 4
  | 175 => 5
  | 176 => 6
  | 177 => 7
  | _ => 0

def slotsThree : List VReg := [34,35]
def slotsEight : List VReg := [171,172,173,174,175,176,177]
def tracked : List VReg := slotsThree ++ slotsEight

def Known (x : LowerObservation.Input) (specs : List SerializedAccSpec) (ir : IRState) (r : VReg) : Prop :=
  ir.vregs r = accPtr x.ptr specs (slotIndex r) ∧ slotIndex r < specs.length

def blockThree : Block :=
  {id := 19, stmts := (chain 5 [34,35,36] ++ [Stmt.binImm .add64 37 31 (-3)]).toArray,
   term := .jmp 20 #[36,37]}
def blockEight : Block :=
  {id := 102, stmts := (chain 5 [171,172,173,174,175,176,177,178] ++ [Stmt.binImm .add64 179 168 (-8)]).toArray,
   term := .jmp 103 #[178,179]}

theorem actual_three : findBlock? program.entry.blocks.toList 19 = some blockThree := rfl
theorem actual_eight : findBlock? program.entry.blocks.toList 102 = some blockEight := rfl

private theorem current_layout {x : LowerObservation.Input} {specs ixLen f fc bid saved ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (parser : MachineParserMemory.parserBlock bid = true) :
    ValidSerializedInput ({mem := ir.mem} : SvmState) x.ptr specs ixLen := by
  have memory : ir.mem = x.initMem := by
    rcases MachineParserMemory.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result parser
  rw [memory]
  exact layout

/-- The actual three-call parser seeds the two account registers used by every
later withdrawal account access. -/
theorem three {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 19) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      blockThree.stmts.toList ir env = some (post, final)) :
    ∀ r ∈ slotsThree, Known x specs post r := by
  have count : 3 ≤ specs.length := by
    rcases MachineParserCount.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result.1 rfl
  have current := current_layout layout reach (by rfl)
  have first := MachineFirstAccount.reached_first reach (by decide) specs
  change evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
    (chain 5 [34,35,36] ++ [Stmt.binImm .add64 37 31 (-3)]) ir env = some (post, final) at run
  rw [eval_append] at run
  split at run
  · cases run
  · rename_i mid host prefixRun
    have parsed := executes [34,35,36] 5 fuel x.ptr specs ixLen 0 ir mid env host current
      (by simpa using count) first prefixRun
    obtain ⟨rfl,rfl⟩ := parsed
    intro r member
    have absent : ∀ s ∈ [Stmt.binImm .add64 37 31 (-3)], s.defReg? ≠ some r := by
      intro s hs
      simp only [List.mem_singleton] at hs
      subst s
      simp only [slotsThree, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide
    have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel _ _ post _ final r absent run
    refine ⟨?_, ?_⟩
    · rw [same]
      simp only [slotsThree, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [chainState, slotIndex, IRState.setVReg]
    · simp only [slotsThree, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp only [slotIndex] <;> omega

/-- The actual eight-call creation parser authenticates all seven subsequent
slot registers from the original serialized account list. -/
theorem eight {x : LowerObservation.Input} {specs ixLen f fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 102) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      blockEight.stmts.toList ir env = some (post, final)) :
    ∀ r ∈ slotsEight, Known x specs post r := by
  have count : 8 ≤ specs.length := by
    rcases MachineParserCount.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result.2 rfl
  have current := current_layout layout reach (by rfl)
  have first := MachineFirstAccount.reached_first reach (by decide) specs
  change evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
    (chain 5 [171,172,173,174,175,176,177,178] ++ [Stmt.binImm .add64 179 168 (-8)]) ir env = some (post, final) at run
  rw [eval_append] at run
  split at run
  · cases run
  · rename_i mid host prefixRun
    have parsed := executes [171,172,173,174,175,176,177,178] 5 fuel x.ptr specs ixLen 0 ir mid env host current
      (by simpa using count) first prefixRun
    obtain ⟨rfl,rfl⟩ := parsed
    intro r member
    have absent : ∀ s ∈ [Stmt.binImm .add64 179 168 (-8)], s.defReg? ≠ some r := by
      intro s hs
      simp only [List.mem_singleton] at hs
      subst s
      simp only [slotsEight, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have same := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel _ _ post _ final r absent run
    refine ⟨?_, ?_⟩
    · rw [same]
      simp only [slotsEight, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chainState, slotIndex, IRState.setVReg]
    · simp only [slotsEight, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [slotIndex] <;> omega

end VaultV1.Proofs.MachineSlotSeeds
