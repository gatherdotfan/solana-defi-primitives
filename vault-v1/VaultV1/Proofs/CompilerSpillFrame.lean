import VaultV1.Proofs.CompilerRent
import LeanSVM.Compiler.ProgramCallRefinement

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerSyscallFraming

namespace VaultV1.Proofs.CompilerSpillFrame

/-!
Actual runtime syscall framing across arbitrary differences in compiler-private
memory. These are semantic leaves, not a certificate that every reachable Vault
call has the required input/output geometry. The private region `S` may include
outer frames; `F` is the current frame whose contents must survive the call.
No syscall checker or runtime definition is changed here.
-/

/-- The Rent syscall preserves every reserved byte outside its actual 24-byte
output, including null/error branches. -/
theorem rent_call_protected (F : UInt64 → Prop) (args : Args)
    (mem : Memory) (host : SvmMeta) (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (bound : args.1.toNat + 24 ≤ 2 ^ 64)
    (separate : BufferSeparated args.1 24 F)
    (run : solanaSyscallSem.call "sol_get_rent_sysvar" args mem host = some (rv, post, host')) :
    ∀ a, F a → post a = mem a := by
  rw [CompilerRent.rent_call] at run
  split at run
  · cases run
    exact fun _ _ => rfl
  · split at run
    · cases run
    · cases run
      exact CompilerRent.rent_protected _ _ F bound separate

/-- The exact machine spill obligation for Rent, with complete host equality
and no premise assuming the result of the machine-side call. -/
theorem rent_spill_frame (S F : UInt64 → Prop) (args : Args)
    (irMem machMem : Memory) (host : SvmMeta) (rv : UInt64)
    (post : Memory) (host' : SvmMeta)
    (agree : MemAgreeOutside S irMem machMem)
    (bound : args.1.toNat + 24 ≤ 2 ^ 64)
    (separate : BufferSeparated args.1 24 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_rent_sysvar" args m host)
      irMem machMem rv post host' := by
  constructor
  · intro run
    obtain ⟨m, hm, _⟩ := CompilerRent.rent_calls_agree S args irMem machMem host rv post host' agree run
    exact ⟨m, hm⟩
  · intro run post₂ run₂
    obtain ⟨m, hm, ha⟩ := CompilerRent.rent_calls_agree S args irMem machMem host rv post host' agree run
    dsimp only at run₂
    rw [run₂] at hm
    cases hm
    exact ⟨ha, rent_call_protected F args machMem host rv post₂ host' bound separate run₂⟩

/-- Runtime error versus success is independent of every memory byte for Rent. -/
theorem rent_failure_agreement (args : Args) (irMem machMem : Memory) (host : SvmMeta) :
    solanaSyscallSem.call "sol_get_rent_sysvar" args irMem host = none ↔
    solanaSyscallSem.call "sol_get_rent_sysvar" args machMem host = none := by
  rw [CompilerRent.rent_call, CompilerRent.rent_call]
  split <;> (try split) <;> simp

private theorem mem_bytes (s : SvmState) (p : UInt64) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, ih]; rfl

/-- Visible seed descriptors and all their referenced bytes suffice to derive
identical runtime seed decoding, including every malformed-seed rejection. -/
theorem decode_seeds_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : SlicesVisible S s p n) :
    decodeSignerSeedGroup s.mem p n = decodeSignerSeedGroup t.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hp := readWord_agree S s t p agree visible.1
    have hl := readWord_agree S s t (p + 8) agree visible.2.1
    have hb := readBytes_agree S s t (s.readU64 p) (s.readU64 (p + 8)).toNat
      agree visible.2.2.1
    have tail := ih (p + 16) visible.2.2.2
    change memReadU64 s.mem p = memReadU64 t.mem p at hp
    change memReadU64 s.mem (p + 8) = memReadU64 t.mem (p + 8) at hl
    rw [← mem_bytes, ← mem_bytes] at hb
    change memReadBytes s.mem (memReadU64 s.mem p) (memReadU64 s.mem (p + 8)).toNat =
      memReadBytes t.mem (memReadU64 s.mem p) (memReadU64 s.mem (p + 8)).toNat at hb
    simp only [decodeSignerSeedGroup, ← hp, ← hl, ← tail]
    split
    · rfl
    · split
      · rfl
      · rw [hb]

/-- Complete compiler-level PDA semantics, including malformed inputs, exhausted
bump search, and rejected output overlap. -/
theorem pda_call (p n pid out bp : UInt64) (mem : Memory) (host : SvmMeta) :
    solanaSyscallSem.call "sol_try_find_program_address" (p, n, pid, out, bp) mem host =
      if pid == 0 || n > MAX_PDA_SEEDS || (n != 0 && (p == 0 || p.toNat % 8 != 0)) then none
      else match decodeSignerSeedGroup mem p n.toNat with
      | none => none
      | some seeds =>
        if n == MAX_PDA_SEEDS then some ((1 : UInt64), mem, host)
        else match tryFindPda seeds ((SvmState.ofMemMeta mem host).readBytes pid 32) with
        | none => some ((1 : UInt64), mem, host)
        | some (digest, bump) =>
          if out == 0 || bp == 0 || (out.toNat ≤ bp.toNat && bp.toNat < out.toNat + 32) then none
          else some ((0 : UInt64), (((SvmState.ofMemMeta mem host).writeU8 bp bump).writeBytes out digest).mem, host) := by
  change (match sysTryFindProgramAddress p n pid out bp (SvmState.ofMemMeta mem host) with
    | .ok rc t => some (rc, t.mem, t.toMeta)
    | .err _ _ => none) = _
  unfold sysTryFindProgramAddress
  by_cases invalid : (pid == 0 || n > MAX_PDA_SEEDS || (n != 0 && (p == 0 || p.toNat % 8 != 0))) = true
  · simp only [invalid, ite_true]
  · simp only [invalid, Bool.false_eq_true, ite_false]
    cases decoded : decodeSignerSeedGroup mem p n.toNat with
    | none =>
      simp only [show (SvmState.ofMemMeta mem host).mem = mem from rfl, decoded]
    | some seeds =>
      simp only [show (SvmState.ofMemMeta mem host).mem = mem from rfl, decoded]
      by_cases full : (n == MAX_PDA_SEEDS) = true
      · simp only [full, ite_true]
        rfl
      · simp only [full, Bool.false_eq_true, ite_false, tryFindPdaDecoded]
        cases found : tryFindPda seeds ((SvmState.ofMemMeta mem host).readBytes pid 32) with
        | none => rfl
        | some pair =>
          rcases pair with ⟨digest, bump⟩
          simp only [applyPdaResult]
          by_cases outputs : (out == 0 || bp == 0 ||
            (out.toNat ≤ bp.toNat && bp.toNat < out.toNat + 32)) = true
          · simp only [outputs, ite_true]
          · simp only [outputs, Bool.false_eq_true, ite_false, writeBytes_meta]
            rfl

/-- Actual PDA calls agree in return code and every host field. Seed-decoding
equality is derived from visible descriptors and their referenced bytes. -/
theorem pda_calls_agree_all (S : UInt64 → Prop) (p n pid out bp : UInt64)
    (irMem machMem : Memory) (host : SvmMeta) (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (agree : MemAgreeOutside S irMem machMem)
    (seedsVisible : SlicesVisible S (SvmState.ofMemMeta irMem host) p n.toNat)
    (programVisible : BytesVisible S pid 32)
    (run : solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) irMem host =
      some (rv, post, host')) :
    ∃ post₂, solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) machMem host =
      some (rv, post₂, host') ∧ MemAgreeOutside S post post₂ := by
  have hd := decode_seeds_agree S (SvmState.ofMemMeta irMem host)
    (SvmState.ofMemMeta machMem host) p n.toNat agree seedsVisible
  have hp := readBytes_agree S (SvmState.ofMemMeta irMem host)
    (SvmState.ofMemMeta machMem host) pid 32 agree programVisible
  change decodeSignerSeedGroup irMem p n.toNat = decodeSignerSeedGroup machMem p n.toNat at hd
  rw [pda_call] at run ⊢
  rw [← hd, ← hp]
  split at run
  · cases run
  next invalid =>
    simp only [invalid, Bool.false_eq_true, ite_false]
    split at run
    · cases run
    next seeds decoded =>
      split at run
      next full =>
        cases run
        exact ⟨machMem, by simp only [full, ite_true], agree⟩
      next full =>
        simp only [full, Bool.false_eq_true, ite_false]
        split at run
        next exhausted =>
          cases run
          exact ⟨machMem, by rfl, agree⟩
        next digest bump found =>
          split at run
          · cases run
          next outputs =>
            cases run
            refine ⟨(((SvmState.ofMemMeta machMem host).writeU8 bp bump).writeBytes out digest).mem,
              by simp only [outputs, Bool.false_eq_true, ite_false], ?_⟩
            apply writeBytes_agree S
            intro a ha
            simp only [SvmState.writeU8]
            split
            · rfl
            · exact agree a ha

/-- Actual PDA output writes preserve the reserved machine frame. Digest length
is obtained from the runtime's canonical search theorem, not assumed. -/
theorem pda_call_protected (F : UInt64 → Prop) (p n pid out bp : UInt64)
    (mem : Memory) (host : SvmMeta) (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (bound : out.toNat + 32 ≤ 2 ^ 64) (separate : BufferSeparated out 32 F)
    (bumpSeparate : ¬ F bp)
    (run : solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) mem host =
      some (rv, post, host')) :
    ∀ a, F a → post a = mem a := by
  rw [pda_call] at run
  split at run
  · cases run
  · split at run
    · cases run
    next seeds decoded =>
      split at run
      · cases run
        exact fun _ _ => rfl
      · split at run
        · cases run
          exact fun _ _ => rfl
        next digest bump found =>
          have length := (tryFindPda_some_spec seeds
            ((SvmState.ofMemMeta mem host).readBytes pid 32) found).2.2.2.1
          split at run
          · cases run
          · cases run
            intro a ha
            have outside : ¬ Buffer out 32 a := fun inside => separate a inside ha
            have neq : a ≠ bp := fun eq => bumpSeparate (eq ▸ ha)
            have frame := SvmState.writeBytes_mem_outside
              ((SvmState.ofMemMeta mem host).writeU8 bp bump) out digest a
              (by omega) (by unfold Buffer at outside; omega)
            rw [frame]
            simp only [SvmState.writeU8, beq_false_of_ne neq, Bool.false_eq_true, ite_false]
            rfl

/-- The exact machine spill obligation for every successful actual PDA call,
including the no-bump and seed-limit return paths. -/
theorem pda_spill_frame (S F : UInt64 → Prop) (p n pid out bp : UInt64)
    (irMem machMem : Memory) (host : SvmMeta) (rv : UInt64) (post : Memory) (host' : SvmMeta)
    (agree : MemAgreeOutside S irMem machMem)
    (seedsVisible : SlicesVisible S (SvmState.ofMemMeta irMem host) p n.toNat)
    (programVisible : BytesVisible S pid 32)
    (bound : out.toNat + 32 ≤ 2 ^ 64) (separate : BufferSeparated out 32 F)
    (bumpSeparate : ¬ F bp) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) m host)
      irMem machMem rv post host' := by
  constructor
  · intro run
    obtain ⟨m, hm, _⟩ := pda_calls_agree_all S p n pid out bp irMem machMem host rv post host'
      agree seedsVisible programVisible run
    exact ⟨m, hm⟩
  · intro run post₂ run₂
    obtain ⟨m, hm, ha⟩ := pda_calls_agree_all S p n pid out bp irMem machMem host rv post host'
      agree seedsVisible programVisible run
    dsimp only at run₂
    rw [run₂] at hm
    cases hm
    exact ⟨ha, pda_call_protected F p n pid out bp machMem host rv post₂ host'
      bound separate bumpSeparate run₂⟩

/-- Rejection as well as success status agrees under the same visible-input
geometry. No successful PDA or canonical-bump premise is required. -/
theorem pda_failure_agreement (S : UInt64 → Prop) (p n pid out bp : UInt64)
    (irMem machMem : Memory) (host : SvmMeta)
    (agree : MemAgreeOutside S irMem machMem)
    (seedsVisible : SlicesVisible S (SvmState.ofMemMeta irMem host) p n.toNat)
    (programVisible : BytesVisible S pid 32) :
    solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) irMem host = none ↔
    solanaSyscallSem.call "sol_try_find_program_address" (p,n,pid,out,bp) machMem host = none := by
  have hd := decode_seeds_agree S (SvmState.ofMemMeta irMem host)
    (SvmState.ofMemMeta machMem host) p n.toNat agree seedsVisible
  have hp := readBytes_agree S (SvmState.ofMemMeta irMem host)
    (SvmState.ofMemMeta machMem host) pid 32 agree programVisible
  change decodeSignerSeedGroup irMem p n.toNat = decodeSignerSeedGroup machMem p n.toNat at hd
  rw [pda_call, pda_call, ← hd, ← hp]
  split
  · rfl
  · split
    · rfl
    · split
      · simp
      · split
        · simp
        · split <;> simp

end VaultV1.Proofs.CompilerSpillFrame
