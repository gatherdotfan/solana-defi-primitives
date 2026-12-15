import VaultV1.Proofs.MachineNativeMeta
import VaultV1.Proofs.MachineSignerSeedsReach
import VaultV1.Proofs.MachineAssignInputsReach
import VaultV1.Proofs.MachineCpiNativeInputsReach
import VaultV1.Proofs.MachineCpiReadFootprintReach
import VaultV1.Proofs.MachineCpiGroupsReach
import VaultV1.Proofs.MachineCpiReach
import VaultV1.Proofs.MachineLinkedRuntimeFrontier

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineDefaultCpiFrontier
open ArtifactMachine MachineFrameGeometry

/-- The exact remaining live CPI input relation after the outer invocation
spans and native host provenance are proved. -/
def Inner (x : Input) (ir : IRState) (md : SvmMeta) : Prop :=
  let s := SvmState.ofMemMeta ir.mem md
  let buffer := x.initStackSp - 448 + 280
  CompilerCpiPrivileges.Visible (privateRegion x.initStackSp) s
      (Create.invocation s buffer) ∧
    CompilerCpiWindows.Visible (privateRegion x.initStackSp)
      (Create.invocation s buffer) ∧
    CompilerNativeCpi.Inputs (privateRegion x.initStackSp)
      (privateRegion x.initStackSp) s (Create.invocation s buffer)

/-- For a default top-level SDK transaction, full optimized-program runtime
admissibility now follows solely from the nested live CPI input relation at
the two reached native calls. Rent, PDA, ordinary memory, outer CPI records,
and native host metadata are discharged. -/
theorem of_inner (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (pending : ∀ f fc d saved dst args ss ir md,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir md →
      Inner (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        ir md) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply MachineLinkedRuntimeFrontier.of_remaining c metas signers ix programId
    defaultCpiHandler [] bounds bounded
  intro f fc d saved dst sym args ss ir md reach left mem rv mem' md' agree
  change sym = "sol_invoke_signed_c" at left
  subst sym
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have nested := pending f fc d saved dst args ss ir md reach
  dsimp only [Inner] at nested
  obtain ⟨privileges,windows,inputs⟩ := nested
  have frame := MachineCpiReach.reached_cpi_frame_of_live reach room
    privileges windows inputs
    (MachineNativeMeta.default_cpi_host c metas signers ix programId reach)
    mem rv mem' md'
    (by simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
  simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame

/-- Reduced live frontier: Allocate's native-input relation is proved. Both
calls still need nested privilege/window visibility; Assign additionally needs
its native-input relation, including the post-Allocate data-length bound. -/
def Remaining (x : Input) (dst : Option VReg) (ir : IRState) (md : SvmMeta) : Prop :=
  let s := SvmState.ofMemMeta ir.mem md
  let buffer := x.initStackSp - 448 + 280
  CompilerCpiPrivileges.Visible (privateRegion x.initStackSp) s (Create.invocation s buffer) ∧
    CompilerCpiWindows.Visible (privateRegion x.initStackSp) (Create.invocation s buffer) ∧
    (dst = some 591 → CompilerNativeCpi.Inputs (privateRegion x.initStackSp)
      (privateRegion x.initStackSp) s (Create.invocation s buffer))

/-- The actual Allocate host input obligation is discharged before invoking the
existing full runtime-admissibility composition. Remaining premises are stated
explicitly and contain no desired Vault postcondition. -/
theorem of_remaining (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (pending : ∀ f fc d saved dst args ss ir md,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir md →
      Remaining (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        dst ir md) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply of_inner c metas signers ix programId bounds bounded
  intro f fc d saved dst args ss ir md reach
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  obtain ⟨privileges,windows,assign⟩ := pending f fc d saved dst args ss ir md reach
  refine ⟨privileges,windows,?_⟩
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨_,_,allocate,_,_,_⟩ | ⟨_,_,assignment,_,_,_⟩
  · subst dst
    have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers
      ix programId defaultCpiHandler [] bounds
    have adjusted := Create.serialized_stack_update
      (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
    have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
        (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
      validSerializedInput_of_mem_eq
        (s0 := SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler [])
        (s1 := ({mem := x.initMem} : SvmState)) (by rfl) adjusted
    have count : metas.length ≤ MAX_TX_ACCOUNTS := by
      simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
    have headroom := MachineWideHeadroom.authentic c metas signers bounded count
    have room : 568 ≤ x.initStackSp.toNat := by
      change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
      have g := MachineRuntimeFrame.authentic_stack_geometry
      omega
    have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat :=
      MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
    have inputs := MachineCpiNativeInputsReach.allocate_inputs layout headroom room below reach
    have address : x.initStackSp - 448 + 280 = x.initStackSp - 168 := by
      simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
      rfl
    rw [← address] at inputs
    exact inputs
  · exact assign assignment


/-- Only nested signer-seed visibility and Assign native inputs remain. The
actual marshalling proves all other privilege reads and writeback windows. -/
def SeedAndAssign (x : Input) (dst : Option VReg) (ir : IRState) (md : SvmMeta) : Prop :=
  LeanSVM.Compiler.LowerSyscallFraming.SlicesVisible (privateRegion x.initStackSp)
    (SvmState.ofMemMeta ir.mem md) (x.initStackSp - 256) 3 ∧
  (dst = some 591 → CompilerNativeCpi.Inputs (privateRegion x.initStackSp)
    (privateRegion x.initStackSp) (SvmState.ofMemMeta ir.mem md)
    (Create.invocation (SvmState.ofMemMeta ir.mem md) (x.initStackSp - 448 + 280)))

/-- Reduced default runtime boundary, with reader footprints derived from the
reached source images rather than supplied as independent assumptions. -/
theorem of_seed_and_assign (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (pending : ∀ f fc d saved dst args ss ir md,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir md →
      SeedAndAssign (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        dst ir md) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply of_remaining c metas signers ix programId bounds bounded
  intro f fc d saved dst args ss ir md reach
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  obtain ⟨slices,assign⟩ := pending f fc d saved dst args ss ir md reach
  have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers
    ix programId defaultCpiHandler [] bounds
  have adjusted := Create.serialized_stack_update
    (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
  have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq
      (s0 := SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler [])
      (s1 := ({mem := x.initMem} : SvmState)) (by rfl) adjusted
  have count : metas.length ≤ MAX_TX_ACCOUNTS := by
    simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
  have headroom := MachineWideHeadroom.authentic c metas signers bounded count
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat :=
    MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have groups := MachineCpiGroupsReach.reached_of_slices room reach slices
  have groupAddress : x.initStackSp - 168 + 152 = x.initStackSp - 16 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  have address : x.initStackSp - 448 + 280 = x.initStackSp - 168 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  rw [← groupAddress] at groups
  have privileges := MachineCpiReadFootprintReach.privileges_of_groups layout headroom room below reach groups
  have windows := MachineCpiReadFootprintReach.windows layout headroom room below reach
  rw [← address] at privileges windows
  exact ⟨privileges,windows,assign⟩


/-- Default-host runtime admissibility now requires only visibility of the three
live signer seeds. Both native input relations, including Assign's serialized
length, follow from actual execution. -/
theorem of_seeds (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (seeds : ∀ f fc d saved dst args ss ir md,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir md →
      LeanSVM.Compiler.LowerSyscallFraming.SlicesVisible
        (privateRegion (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []).initStackSp)
        (SvmState.ofMemMeta ir.mem md)
        ((SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []).initStackSp - 256) 3) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply of_seed_and_assign c metas signers ix programId bounds bounded
  intro f fc d saved dst args ss ir md reach
  refine ⟨seeds _ _ _ _ _ _ _ _ _ reach, ?_⟩
  intro assign
  subst dst
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers
    ix programId defaultCpiHandler [] bounds
  have adjusted := Create.serialized_stack_update
    (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
  have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq
      (s0 := SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler [])
      (s1 := ({mem := x.initMem} : SvmState)) (by rfl) adjusted
  have count : metas.length ≤ MAX_TX_ACCOUNTS := by
    simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
  have headroom := MachineWideHeadroom.authentic c metas signers bounded count
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat :=
    MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have hosts : MachineAssignLengthReach.NativeCalls x := by
    intro f fc d saved ir env args rest reached
    exact MachineNativeMeta.default_reached c metas signers ix programId reached
  have inputs := MachineAssignInputsReach.inputs layout headroom room below hosts reach
  have address : x.initStackSp - 448 + 280 = x.initStackSp - 168 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  rw [← address] at inputs
  exact inputs


/-- Complete runtime admissibility for bounded authentic default-host inputs.
Every reached memory access and syscall footprint follows from the actual
optimized program. There is no pending CPI visibility or input-relation premise. -/
theorem authentic (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply of_seeds c metas signers ix programId bounds bounded
  intro f fc d saved dst args ss ir md reach
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers
    ix programId defaultCpiHandler [] bounds
  have adjusted := Create.serialized_stack_update
    (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
  have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq
      (s0 := SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler [])
      (s1 := ({mem := x.initMem} : SvmState)) (by rfl) adjusted
  have count : metas.length ≤ MAX_TX_ACCOUNTS := by
    simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
  have headroom := MachineWideHeadroom.authentic c metas signers bounded count
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat :=
    MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have hosts : MachineAssignLengthReach.NativeCalls x := by
    intro f fc d saved ir env args rest reached
    exact MachineNativeMeta.default_reached c metas signers ix programId reached
  exact MachineSignerSeedsReach.at_call layout headroom room below hosts reach

end VaultV1.Proofs.MachineDefaultCpiFrontier
