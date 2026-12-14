import VaultV1.Proofs.CreateWriteback

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

private theorem equal_range (before after : Ptr → UInt8) (p : Ptr) (n : Nat)
    (same : ∀ i, i < n → before (p + UInt64.ofNat i) = after (p + UInt64.ofNat i)) :
    memEqRangeBool before after p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first := same 0 (by omega)
    simp only [UInt64.reduceOfNat, UInt64.add_zero] at first
    rw [memEqRangeBool, first, beq_self_eq_true, Bool.true_and]
    apply ih
    intro i hi
    have next := same (i + 1) (by omega)
    simpa only [UInt64.ofNat_add, UInt64.add_assoc, UInt64.reduceOfNat,
      UInt64.add_comm (UInt64.ofNat i) 1] using next

/-- Input-only serialized-slot geometry for the runtime's baseline check. -/
structure BaselineSlotGeometry (mem : Ptr → UInt8) (slot : Ptr) : Prop where
  above : ACC_MEM_LO.toNat ≤ slot.toNat
  bound : slot.toNat + 88 + (memReadU64 mem (slot + 80)).toNat < 2 ^ 64

/-- Scratch-only preparation passes the runtime's direct-diff guard. This
constructs the guard from equality on account memory and serialized bounds;
no invocation-success or post-state invariant is assumed. -/
theorem baseline_unchanged (before after : Ptr → UInt8) (programId : List UInt8)
    (slots : List (Ptr × Bool))
    (geometry : ∀ slot, slot ∈ slots → BaselineSlotGeometry before slot.1)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → after x = before x) :
    cpiDirectDiffValid before after programId slots = true := by
  unfold cpiDirectDiffValid
  apply List.all_eq_true.mpr
  intro slot member
  have g := geometry slot member
  let p := slot.1
  let len := memReadU64 before (p + 80)
  have slotBound : p.toNat + 88 + len.toNat < 2 ^ 64 := g.bound
  have nOff (off : Ptr) (fits : off.toNat < 88) :
      (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have word (off : Ptr) (fits : off.toNat + 8 ≤ 88) :
      memReadU64 after (p + off) = memReadU64 before (p + off) := by
    have natOff := nOff off (by omega)
    apply readU64_eq_of_memEqRange (s1 := {mem := after}) (s2 := {mem := before})
      (by rw [natOff]; omega)
    intro x inside
    apply frame
    change (p + off).toNat ≤ x.toNat ∧ x.toNat < (p + off).toNat + 8 at inside
    rw [natOff] at inside
    have above : ACC_MEM_LO.toNat ≤ p.toNat := g.above
    omega
  have n40 := nOff 40 (by decide)
  have n88 : (p + 88).toNat = p.toNat + 88 :=
    u64_add_toNat_noWrap (by change p.toNat + 88 < 2 ^ 64; omega)
  have range (q : Ptr) (n : Nat) (lo : ACC_MEM_LO.toNat ≤ q.toNat)
      (bound : q.toNat + n ≤ 2 ^ 64) : memEqRangeBool before after q n = true := by
    apply equal_range
    intro i hi
    have offset : (q + UInt64.ofNat i).toNat = q.toNat + i :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact (frame _ (by rw [offset]; omega)).symm
  have owner := range (p + 40) 32 (by rw [n40]; have := g.above; change ACC_MEM_LO.toNat ≤ p.toNat at this; omega)
    (by rw [n40]; simp only [UInt64.reduceToNat]; omega)
  have data := range (p + 88) len.toNat (by rw [n88]; have := g.above; change ACC_MEM_LO.toNat ≤ p.toNat at this; omega)
    (by rw [n88]; omega)
  have growthFits : len.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    have above : ACC_MEM_LO.toNat ≤ p.toNat := g.above
    have large : 10240 < ACC_MEM_LO.toNat := by decide
    change len.toNat + 10240 < 2 ^ 64
    omega
  have growth : len ≤ len + MAX_PERMITTED_DATA_INCREASE := by
    rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap growthFits]
    omega
  dsimp only [p] at word owner
  dsimp only [len, p] at data
  dsimp only [len, p] at growth
  simp [word 72 (by decide), word 80 (by decide), owner, data, growth]

/-- Account-memory consistency of an installed baseline is sufficient after
arbitrary scratch-only preparation. No guard-success assumption is required. -/
theorem baseline_from_consistency {s u : SvmState}
    (sameBaseline : u.cpiBaselineMem = s.cpiBaselineMem)
    (sameSlots : u.cpiBaselineSlots = s.cpiBaselineSlots)
    (geometry : ∀ slot, slot ∈ s.cpiBaselineSlots → BaselineSlotGeometry s.mem slot.1)
    (consistent : ∀ baseline, s.cpiBaselineMem = some baseline →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = baseline x)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
    u.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (u.cpiBaselineMem.getD u.mem) u.mem u.callerProgramId u.cpiBaselineSlots = true := by
  intro active
  cases baselineEq : s.cpiBaselineMem with
  | none => rw [sameBaseline, baselineEq] at active; cases active
  | some baseline =>
    rw [sameBaseline, baselineEq, sameSlots]
    simp only [Option.getD_some]
    apply baseline_unchanged
    · intro slot member
      have g := geometry slot member
      have bound := g.bound
      have above := g.above
      have offset : (slot.1 + 80).toNat = slot.1.toNat + 80 :=
        u64_add_toNat_noWrap (by change slot.1.toNat + 80 < 2 ^ 64; omega)
      have sizeEq : memReadU64 baseline (slot.1 + 80) = memReadU64 s.mem (slot.1 + 80) := by
        apply readU64_eq_of_memEqRange (s1 := {mem := baseline}) (s2 := s)
          (by rw [offset]; omega)
        intro x inside
        have lo : ACC_MEM_LO.toNat ≤ x.toNat := by
          change (slot.1 + 80).toNat ≤ x.toNat ∧ x.toNat < (slot.1 + 80).toNat + 8 at inside
          rw [offset] at inside
          omega
        exact (consistent baseline baselineEq x lo).symm
      exact ⟨above, by rw [sizeEq]; exact bound⟩
    · intro x above
      exact (frame x above).trans (consistent baseline baselineEq x above)

end VaultV1.Proofs.Create
