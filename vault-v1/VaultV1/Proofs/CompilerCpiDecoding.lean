import VaultV1.Proofs.CompilerSpillFrame
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.CompilerCpiDecoding

/-! Read-footprint lemmas for the actual CPI decoder and PDA signer checks.
These derive agreement from bytes outside compiler-private memory, including
malformed-input branches. Native System execution and runtime writeback remain
separate obligations; arbitrary host-handler privacy is not assumed. -/

def InfoVisible (S : UInt64 → Prop) (p : UInt64) : Prop :=
  WordVisible S p ∧ WordVisible S (p + 8) ∧ WordVisible S (p + 16) ∧
    WordVisible S (p + 24) ∧ WordVisible S (p + 32) ∧ ¬ S (p + 48) ∧ ¬ S (p + 49)

def InfosVisible (S : UInt64 → Prop) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => InfoVisible S p ∧ InfosVisible S (p + 56) n

def MetasVisible (S : UInt64 → Prop) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => WordVisible S p ∧ ¬ S (p + 8) ∧ ¬ S (p + 9) ∧ MetasVisible S (p + 16) n

def InstructionVisible (S : UInt64 → Prop) (p : UInt64) : Prop :=
  WordVisible S p ∧ WordVisible S (p + 8) ∧ WordVisible S (p + 16) ∧
    WordVisible S (p + 24) ∧ WordVisible S (p + 32)

def GroupsVisible (S : UInt64 → Prop) (s : SvmState) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => WordVisible S p ∧ WordVisible S (p + 8) ∧
    SlicesVisible S s (s.readU64 p) (s.readU64 (p + 8)).toNat ∧
    GroupsVisible S s (p + 16) n

private theorem raw_word (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : WordVisible S p) :
    memReadU64 s.mem p = memReadU64 t.mem p := readWord_agree S s t p agree visible

private theorem mem_bytes (s : SvmState) (p : UInt64) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, ih]; rfl

theorem raw_bytes (S : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : BytesVisible S p n) :
    memReadBytes s.mem p n = memReadBytes t.mem p n := by
  rw [mem_bytes, mem_bytes]
  exact readBytes_agree S s t p n agree visible

/-- Account-info equality is derived from its actual decoder footprint. -/
theorem infos_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : InfosVisible S p n) :
    decodeCpiInfos s.mem p n = decodeCpiInfos t.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨words, tail⟩ := visible
    obtain ⟨w0, w8, w16, w24, w32, b48, b49⟩ := words
    simp only [decodeCpiInfos, raw_word S s t p agree w0,
      raw_word S s t (p + 8) agree w8, raw_word S s t (p + 16) agree w16,
      raw_word S s t (p + 24) agree w24, raw_word S s t (p + 32) agree w32,
      agree _ b48, agree _ b49, ih (p + 56) tail]

/-- Requested account metas agree at their actual decoder footprint. -/
theorem metas_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : MetasVisible S p n) :
    decodeCpiMetas s.mem p n = decodeCpiMetas t.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨word, b8, b9, tail⟩ := visible
    simp only [decodeCpiMetas, raw_word S s t p agree word,
      agree _ b8, agree _ b9, ih (p + 16) tail]

/-- Full actual invocation-record equality, including host-installed privilege
provenance; pointed-to payload/seed visibility remains separate. -/
theorem invocation_agree (S : UInt64 → Prop) (s t : SvmState)
    (ix infos count seeds groups : UInt64) (pid : List UInt8) (allocated : UInt64)
    (privileges : UInt64 → Option (Bool × Bool))
    (agree : MemAgreeOutside S s.mem t.mem)
    (instruction : InstructionVisible S ix) (visible : InfosVisible S infos count.toNat) :
    decodeCpiInvocation s.mem ix infos count seeds groups pid allocated privileges =
      decodeCpiInvocation t.mem ix infos count seeds groups pid allocated privileges := by
  obtain ⟨w0, w8, w16, w24, w32⟩ := instruction
  simp only [decodeCpiInvocation, raw_word S s t ix agree w0,
    raw_word S s t (ix + 8) agree w8, raw_word S s t (ix + 16) agree w16,
    raw_word S s t (ix + 24) agree w24, raw_word S s t (ix + 32) agree w32,
    infos_agree S s t infos count.toNat agree visible]

/-- Every actual seed-group success or rejection is insensitive to private bytes
when the nested descriptor/read footprints are visible. -/
theorem signed_loop_agree (S : UInt64 → Prop) (s t : SvmState)
    (pid : List UInt8) (key groups : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (keyVisible : BytesVisible S key 32)
    (visible : GroupsVisible S s groups n) :
    cpiSignedBySeedsLoop s.mem pid key groups n = cpiSignedBySeedsLoop t.mem pid key groups n := by
  induction n generalizing groups with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w0, w8, slices, tail⟩ := visible
    have hp := raw_word S s t groups agree w0
    have hn := raw_word S s t (groups + 8) agree w8
    have decoded := CompilerSpillFrame.decode_seeds_agree S s t
      (s.readU64 groups) (s.readU64 (groups + 8)).toNat agree slices
    change decodeSignerSeedGroup s.mem (memReadU64 s.mem groups) (memReadU64 s.mem (groups + 8)).toNat =
      decodeSignerSeedGroup t.mem (memReadU64 s.mem groups) (memReadU64 s.mem (groups + 8)).toNat at decoded
    have keyBytes := raw_bytes S s t key 32 agree keyVisible
    have rest := ih (groups + 16) tail
    simp only [cpiSignedBySeedsLoop, ← hp, ← hn, ← rest, ← decoded, ← keyBytes]

/-- Scalar guards and all nested signer failures agree; success is not a premise. -/
theorem signed_agree (S : UInt64 → Prop) (s t : SvmState)
    (pid : List UInt8) (key groups count : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (keyVisible : BytesVisible S key 32)
    (visible : GroupsVisible S s groups count.toNat) :
    cpiSignedBySeeds s.mem pid key groups count = cpiSignedBySeeds t.mem pid key groups count := by
  simp only [cpiSignedBySeeds, signed_loop_agree S s t pid key groups count.toNat agree keyVisible visible]

/-- Authoritative tables are shared host metadata; only the fallback serialized
flag bytes require memory visibility. -/
theorem caller_privileges_agree (S : UInt64 → Prop) (s t : SvmState)
    (privileges : UInt64 → Option (Bool × Bool)) (info : CpiAccountInfo)
    (agree : MemAgreeOutside S s.mem t.mem)
    (signerVisible : ¬ S (info.lamportsPtr - 71))
    (writableVisible : ¬ S (info.lamportsPtr - 70)) :
    cpiCallerPrivileges privileges s.mem info = cpiCallerPrivileges privileges t.mem info := by
  simp only [cpiCallerPrivileges, agree _ signerVisible, agree _ writableVisible]

end VaultV1.Proofs.CompilerCpiDecoding
