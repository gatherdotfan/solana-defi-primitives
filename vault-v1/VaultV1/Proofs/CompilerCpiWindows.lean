import VaultV1.Proofs.CompilerCpiPrivileges
open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiPrivileges
namespace VaultV1.Proofs.CompilerCpiWindows

/-- Actual original/proposed memory reads used by the direct runtime filter. -/
structure Visible (S : UInt64 → Prop) (inv : CpiInvocation) : Prop where
  program : KeyVisible S inv.progKeyPtr
  owner : ∀ info ∈ inv.infos, KeyVisible S info.ownerPtr
  lamports : ∀ info ∈ inv.infos, WordVisible S info.lamportsPtr
  infoLength : ∀ info ∈ inv.infos, WordVisible S (info.infoPtr + 16)
  slotLength : ∀ info ∈ inv.infos, WordVisible S (info.lamportsPtr + 8)

private theorem word (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : WordVisible S p) :
    memReadU64 s.mem p = memReadU64 t.mem p := readWord_agree S s t p agree visible

theorem window_agree (S : UInt64 → Prop) (s t proposed other : SvmState)
    (inv : CpiInvocation) (info : CpiAccountInfo) (member : info ∈ inv.infos)
    (mode : CpiWritebackMode)
    (agree : MemAgreeOutside S s.mem t.mem) (propAgree : MemAgreeOutside S proposed.mem other.mem)
    (privileges : CompilerCpiPrivileges.Visible S s inv) (visible : Visible S inv) :
    cpiWriteWindowOf s.mem proposed.mem inv info mode = cpiWriteWindowOf t.mem other.mem inv info mode := by
  have writable := meta_writable_agree S s t inv info member agree privileges
  have owner := keys_equal_agree S s t info.ownerPtr inv.progKeyPtr agree
    (visible.owner info member) visible.program
  have before := word S s t info.lamportsPtr agree (visible.lamports info member)
  have after := word S proposed other info.lamportsPtr propAgree (visible.lamports info member)
  have length := word S proposed other (info.infoPtr + 16) propAgree (visible.infoLength info member)
  simp only [cpiWriteWindowOf, writable, owner, before, after, length]

private theorem filterMap_agree {α β : Type} (xs : List α) (f g : α → Option β)
    (same : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, same x (by simp)]
    rw [ih (fun a ha => same a (by simp only [List.mem_cons]; exact Or.inr ha))]

/-- Equality of actual write windows follows from actual read footprints. -/
theorem windows_agree (S : UInt64 → Prop) (s t proposed other : SvmState)
    (inv : CpiInvocation) (mode : CpiWritebackMode)
    (agree : MemAgreeOutside S s.mem t.mem) (propAgree : MemAgreeOutside S proposed.mem other.mem)
    (privileges : CompilerCpiPrivileges.Visible S s inv) (visible : Visible S inv) :
    inv.infos.filterMap (cpiWriteWindowOf s.mem proposed.mem inv · mode) =
      inv.infos.filterMap (cpiWriteWindowOf t.mem other.mem inv · mode) := by
  exact filterMap_agree _ _ _ (fun info member => window_agree S s t proposed other inv info member
    mode agree propAgree privileges visible)

/-- Exact budget growth agrees, including each capped/rejected growth branch. -/
theorem growth_agree (S : UInt64 → Prop) (s t proposed other : SvmState)
    (inv : CpiInvocation) (infos : List CpiAccountInfo) (included : ∀ info ∈ infos, info ∈ inv.infos)
    (agree : MemAgreeOutside S s.mem t.mem) (propAgree : MemAgreeOutside S proposed.mem other.mem)
    (privileges : CompilerCpiPrivileges.Visible S s inv) (visible : Visible S inv) :
    cpiTotalDataIncrease s.mem proposed.mem inv infos = cpiTotalDataIncrease t.mem other.mem inv infos := by
  induction infos with
  | nil => rfl
  | cons info infos ih =>
    have member := included info (by simp)
    have writable := meta_writable_agree S s t inv info member agree privileges
    have owner := keys_equal_agree S s t info.ownerPtr inv.progKeyPtr agree
      (visible.owner info member) visible.program
    have length := word S proposed other (info.infoPtr + 16) propAgree (visible.infoLength info member)
    have tail := ih (fun i hi => included i (by simp only [List.mem_cons]; exact Or.inr hi))
    simp only [cpiTotalDataIncrease, writable, owner, length, tail]

/-- Actual data-length admission agrees, without assuming that either side
passes the realloc or allocation-budget guard. -/
theorem lengths_agree (S : UInt64 → Prop) (s t proposed other : SvmState)
    (inv : CpiInvocation) (infos : List CpiAccountInfo) (included : ∀ info ∈ infos, info ∈ inv.infos)
    (agree : MemAgreeOutside S s.mem t.mem) (propAgree : MemAgreeOutside S proposed.mem other.mem)
    (privileges : CompilerCpiPrivileges.Visible S s inv) (visible : Visible S inv) :
    cpiDataLensValid s.mem proposed.mem inv infos = cpiDataLensValid t.mem other.mem inv infos := by
  induction infos with
  | nil => rfl
  | cons info infos ih =>
    have member := included info (by simp)
    have writable := meta_writable_agree S s t inv info member agree privileges
    have owner := keys_equal_agree S s t info.ownerPtr inv.progKeyPtr agree
      (visible.owner info member) visible.program
    have original := word S s t (info.lamportsPtr + 8) agree (visible.slotLength info member)
    have infoLen := word S proposed other (info.infoPtr + 16) propAgree (visible.infoLength info member)
    have slotLen := word S proposed other (info.lamportsPtr + 8) propAgree (visible.slotLength info member)
    have tail := ih (fun i hi => included i (by simp only [List.mem_cons]; exact Or.inr hi))
    change (_ && cpiDataLensValid s.mem proposed.mem inv infos) =
      (_ && cpiDataLensValid t.mem other.mem inv infos)
    simp only [writable, owner, original, infoLen, slotLen, tail]

/-- Exact runtime filtering preserves relational memory agreement once its
windows are derived equal, regardless of which bytes each window admits. -/
theorem filtered_agree (S : UInt64 → Prop) (s t proposed other : SvmState)
    (inv : CpiInvocation) (mode : CpiWritebackMode)
    (agree : MemAgreeOutside S s.mem t.mem) (propAgree : MemAgreeOutside S proposed.mem other.mem)
    (privileges : CompilerCpiPrivileges.Visible S s inv) (visible : Visible S inv) :
    MemAgreeOutside S
      (fun a => if (inv.infos.filterMap (cpiWriteWindowOf s.mem proposed.mem inv · mode)).any (·.contains a)
        then proposed.mem a else s.mem a)
      (fun a => if (inv.infos.filterMap (cpiWriteWindowOf t.mem other.mem inv · mode)).any (·.contains a)
        then other.mem a else t.mem a) := by
  intro a outside
  rw [windows_agree S s t proposed other inv mode agree propAgree privileges visible]
  dsimp only
  split
  · exact propAgree a outside
  · exact agree a outside

end VaultV1.Proofs.CompilerCpiWindows
