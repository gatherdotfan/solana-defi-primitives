import VaultV1.Proofs.CompilerCpiDecoding
import LeanSVM.Verify.CalleeLink
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiDecoding
namespace VaultV1.Proofs.CompilerCpiPrivileges

/-- Exact four-word footprint of runtime public-key comparisons. -/
def KeyVisible (S : UInt64 → Prop) (p : UInt64) : Prop :=
  WordVisible S p ∧ WordVisible S (p + 8) ∧ WordVisible S (p + 16) ∧ WordVisible S (p + 24)

theorem key_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : KeyVisible S p) :
    memReadPubkey s.mem p = memReadPubkey t.mem p := by
  obtain ⟨w0, w8, w16, w24⟩ := visible
  have a := readWord_agree S s t p agree w0
  have b := readWord_agree S s t (p + 8) agree w8
  have c := readWord_agree S s t (p + 16) agree w16
  have d := readWord_agree S s t (p + 24) agree w24
  change memReadU64 s.mem p = memReadU64 t.mem p at a
  change memReadU64 s.mem (p + 8) = memReadU64 t.mem (p + 8) at b
  change memReadU64 s.mem (p + 16) = memReadU64 t.mem (p + 16) at c
  change memReadU64 s.mem (p + 24) = memReadU64 t.mem (p + 24) at d
  simp only [memReadPubkey, a, b, c, d]

theorem keys_equal_agree (S : UInt64 → Prop) (s t : SvmState) (p q : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (vp : KeyVisible S p) (vq : KeyVisible S q) :
    memEq32 s.mem p q = memEq32 t.mem p q := by
  apply Bool.eq_iff_iff.mpr
  rw [memEq32_iff_memReadPubkey, memEq32_iff_memReadPubkey,
    key_agree S s t p agree vp, key_agree S s t q agree vq]

theorem zero_key_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : KeyVisible S p) :
    memIsZero32 s.mem p = memIsZero32 t.mem p := by
  apply Bool.eq_iff_iff.mpr
  rw [memIsZero32_iff_readPubkey s, memIsZero32_iff_readPubkey t]
  exact congrArg (· = Pubkey.zero) (key_agree S s t p agree visible) |>.to_iff

/-- Decoded input footprints, not privilege or signer conclusions. -/
structure Visible (S : UInt64 → Prop) (s : SvmState) (inv : CpiInvocation) : Prop where
  metas : MetasVisible S inv.metasPtr inv.metasLen.toNat
  keys : ∀ info ∈ inv.infos, KeyVisible S info.keyPtr
  bytes : ∀ info ∈ inv.infos, BytesVisible S info.keyPtr 32
  signer : ∀ info ∈ inv.infos, ¬ S (info.lamportsPtr - 71)
  writable : ∀ info ∈ inv.infos, ¬ S (info.lamportsPtr - 70)
  metaKeys : ∀ m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat, KeyVisible S m.pubkeyPtr
  groups : GroupsVisible S s inv.seedsPtr inv.seedsLen.toNat

private theorem find_agree {α : Type} (xs : List α) (f g : α → Bool)
    (same : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, same x (by simp)]
    rw [ih (fun a ha => same a (by simp only [List.mem_cons]; exact Or.inr ha))]

private theorem all_agree {α : Type} (xs : List α) (f g : α → Bool)
    (same : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, same x (by simp)]
    rw [ih (fun a ha => same a (by simp only [List.mem_cons]; exact Or.inr ha))]

private theorem any_agree {α : Type} (xs : List α) (f g : α → Bool)
    (same : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, same x (by simp)]
    rw [ih (fun a ha => same a (by simp only [List.mem_cons]; exact Or.inr ha))]

/-- Runtime privilege validation agrees on rejection as well as acceptance. -/
theorem privileges_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv) :
    cpiPrivilegesValid s.mem inv = cpiPrivilegesValid t.mem inv := by
  have metas := metas_agree S s t inv.metasPtr inv.metasLen.toNat agree visible.metas
  have each (m : CpiAccountMeta) (hm : m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat) :
      (match inv.infos.find? (fun info => memEq32 s.mem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        let flags := cpiCallerPrivileges inv.callerSlotPrivileges s.mem info
        (!m.isWritable || flags.2) && (!m.isSigner || flags.1 ||
          cpiSignedBySeeds s.mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) =
      (match inv.infos.find? (fun info => memEq32 t.mem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        let flags := cpiCallerPrivileges inv.callerSlotPrivileges t.mem info
        (!m.isWritable || flags.2) && (!m.isSigner || flags.1 ||
          cpiSignedBySeeds t.mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) := by
    have found := find_agree inv.infos _ _ (fun info hi =>
      keys_equal_agree S s t info.keyPtr m.pubkeyPtr agree (visible.keys info hi) (visible.metaKeys m hm))
    rw [← found]
    cases outcome : inv.infos.find? (fun info => memEq32 s.mem info.keyPtr m.pubkeyPtr) with
    | none => rfl
    | some info =>
      have member : info ∈ inv.infos := List.mem_of_find?_eq_some outcome
      dsimp only
      rw [caller_privileges_agree S s t inv.callerSlotPrivileges info agree
        (visible.signer info member) (visible.writable info member),
        signed_agree S s t inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen agree
          (visible.bytes info member) visible.groups]
  unfold cpiPrivilegesValid
  rw [← metas]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact all_agree _ _ _ each


/-- Actual effective callee signer rights are preserved across private bytes. -/
theorem callee_signer_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (idx : Nat) (info : CpiAccountInfo) (member : info ∈ inv.infos)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv) :
    cpiCalleeIsSigner s.mem inv idx info = cpiCalleeIsSigner t.mem inv idx info := by
  have metas := metas_agree S s t inv.metasPtr inv.metasLen.toNat agree visible.metas
  have flags := caller_privileges_agree S s t inv.callerSlotPrivileges info agree
    (visible.signer info member) (visible.writable info member)
  have seeds := signed_agree S s t inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    agree (visible.bytes info member) visible.groups
  unfold cpiCalleeIsSigner
  rw [← metas, ← flags, ← seeds]
  split
  · rfl
  · cases entry : (decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => rfl
    | some m =>
      have present : m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat := List.mem_of_getElem? entry
      dsimp only
      rw [keys_equal_agree S s t info.keyPtr m.pubkeyPtr agree
        (visible.keys info member) (visible.metaKeys m present)]

/-- Actual effective callee writable rights are preserved across private bytes. -/
theorem callee_writable_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (idx : Nat) (info : CpiAccountInfo) (member : info ∈ inv.infos)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv) :
    cpiCalleeIsWritable s.mem inv idx info = cpiCalleeIsWritable t.mem inv idx info := by
  have metas := metas_agree S s t inv.metasPtr inv.metasLen.toNat agree visible.metas
  have flags := caller_privileges_agree S s t inv.callerSlotPrivileges info agree
    (visible.signer info member) (visible.writable info member)
  unfold cpiCalleeIsWritable
  rw [← metas, ← flags]
  split
  · rfl
  · cases entry : (decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => rfl
    | some m =>
      have present : m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat := List.mem_of_getElem? entry
      dsimp only
      rw [keys_equal_agree S s t info.keyPtr m.pubkeyPtr agree
        (visible.keys info member) (visible.metaKeys m present)]

/-- The runtime's matching-meta writability predicate agrees as well. -/
theorem meta_writable_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (info : CpiAccountInfo) (member : info ∈ inv.infos)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv) :
    cpiMetaAllowsWrite s.mem inv info = cpiMetaAllowsWrite t.mem inv info := by
  have metas := metas_agree S s t inv.metasPtr inv.metasLen.toNat agree visible.metas
  have flags := caller_privileges_agree S s t inv.callerSlotPrivileges info agree
    (visible.signer info member) (visible.writable info member)
  unfold cpiMetaAllowsWrite
  rw [← metas, ← flags]
  split
  · rfl
  · apply any_agree
    intro m present
    rw [keys_equal_agree S s t info.keyPtr m.pubkeyPtr agree
      (visible.keys info member) (visible.metaKeys m present)]

end VaultV1.Proofs.CompilerCpiPrivileges
