import VaultV1.Proofs.CreateComposition
import VaultV1.Proofs.Dispatch

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.NestedCreation

/-!
The Instructions sysvar remains a top-level transaction view during CPI. Its
reserved-key authenticity and relation to the real top-level instruction are
runtime premises here. These are pointwise rejection theorems for the actual
handler, not a proof of arbitrary nested execution or signature verification.
-/

/-- Offset of the current top-level instruction, read from its actual sysvar. -/
def currentInstructionOffset (s : SvmState) (instructions : AccountView) : UInt64 :=
  let data := AccountView.dataPtr instructions
  let length := s.readU64 (instructions + ABI.accDataLenOffset)
  let current := (s.readU16 (data + (length - 2))).toUInt64
  (s.readU16 (data + (2 + 2 * current))).toUInt64

/-- The current top-level program uses the actual account count in the sysvar,
not an assumed eight-account instruction. The handler itself checks that count. -/
def currentProgramPtr (s : SvmState) (instructions : AccountView) : Ptr :=
  let data := AccountView.dataPtr instructions
  let offset := currentInstructionOffset s instructions
  let count := (s.readU16 (data + offset)).toUInt64
  data + (offset + 2 + 33 * count)

/-- Successful actual signature preflight requires equality with the top-level
program ID at the genuine variable-length sysvar program position. -/
theorem guard_requires_current_program {s t : SvmState}
    {instructions : AccountView} {a b c pid : Ptr}
    (run : requireThreeTransactionSigners instructions a b c pid s = .ok () t) :
    readPubkey s (currentProgramPtr s instructions) = readPubkey s pid := by
  obtain ⟨_, _, _, _, _, _, _, count, _, program, _⟩ := requireThreeTransactionSigners_exact run
  unfold currentProgramPtr currentInstructionOffset
  dsimp only
  rw [count]
  exact program

private theorem unit_exists (p : Unit → Prop) : (∃ u, p u) ↔ p () := by
  constructor
  · rintro ⟨u, h⟩
    cases u
    exact h
  · intro h
    exact ⟨(), h⟩

/-- Whole creation success necessarily executes its actual read-only signature
preflight on the original input state. -/
theorem creation_guard {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig a b c system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, a, b, c, system, instructions, ix, pid) s)
    (run : createVaultAt buffer input s = .ok () t) :
    requireThreeTransactionSigners instructions (AccountView.keyPtr a) (AccountView.keyPtr b)
      (AccountView.keyPtr c) pid s = .ok () s := by
  unfold createVaultAt at run
  obtain ⟨count, s1, countRun, tail1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp countRun
  obtain ⟨_, s2, checkCount, tail2⟩ := (bind_ok_iff ..).mp tail1
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp checkCount
  obtain ⟨tuple, s3, parsed', tail3⟩ := (bind_ok_iff ..).mp tail2
  rw [parsed] at parsed'
  cases parsed'
  simp [-bind_pure_comp, bind_ok_iff, unit_exists, require_ok_iff, loadU8_ok_iff,
    requireWritable_ok_iff, requireSigner_ok_iff, requireKeyNe_ok_iff, and_assoc] at tail3
  obtain ⟨_, _, _, _, _, _, _, _, _, signatureState, signatureRun, _⟩ := tail3
  have same := (requireThreeTransactionSigners_exact signatureRun).1
  rwa [same] at signatureRun

/-- An unrelated top-level program cannot create a Vault through CPI when the
sysvar and executing-program input faithfully describe that runtime context. -/
theorem creation_program_mismatch {buffer input : Ptr} {s t : SvmState}
    {vault recipient multisig a b c system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {topLevel executing : Pubkey}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, a, b, c, system, instructions, ix, pid) s)
    (sysvarProgram : readPubkey s (currentProgramPtr s instructions) = topLevel)
    (executingProgram : readPubkey s pid = executing)
    (different : topLevel ≠ executing) :
    createVaultAt buffer input s ≠ .ok () t := by
  intro run
  have equal := guard_requires_current_program (creation_guard parsed run)
  exact different (sysvarProgram.symm.trans (equal.trans executingProgram))

/-- Rejection is an actual error outcome, not a premise or merely failure to
construct a success proof. Earlier malformed-input checks may reject first. -/
theorem creation_program_mismatch_error {buffer input : Ptr} {s : SvmState}
    {vault recipient multisig a b c system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {topLevel executing : Pubkey}
    (parsed : Input.parseStrict8 input Err.invalidAccountData s =
      .ok (vault, recipient, multisig, a, b, c, system, instructions, ix, pid) s)
    (sysvarProgram : readPubkey s (currentProgramPtr s instructions) = topLevel)
    (executingProgram : readPubkey s pid = executing)
    (different : topLevel ≠ executing) :
    ∃ code post, createVaultAt buffer input s = .err code post := by
  cases run : createVaultAt buffer input s with
  | err code post => exact ⟨code, post, rfl⟩
  | ok result post =>
    cases result
    exact False.elim (creation_program_mismatch parsed sysvarProgram executingProgram different run)

/-- The same mismatch reaches an actual error at the public entrypoint for a
creation instruction. The only assumed parsing fact describes canonical callee
input; no successful guard or failed execution is assumed. -/
theorem public_nested_creation_error {input : Ptr} {s : SvmState}
    {specs : List SerializedAccSpec}
    {vault recipient multisig a b c system instructions : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {topLevel executing : Pubkey}
    (layout : ValidSerializedInput s input specs 2)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
    (parsed : Input.parseStrict8 input Err.invalidAccountData (Withdrawal.workspaceState s) =
      .ok (vault, recipient, multisig, a, b, c, system, instructions, ix, pid) (Withdrawal.workspaceState s))
    (sysvarProgram : readPubkey (Withdrawal.workspaceState s)
      (currentProgramPtr (Withdrawal.workspaceState s) instructions) = topLevel)
    (executingProgram : readPubkey (Withdrawal.workspaceState s) pid = executing)
    (different : topLevel ≠ executing) :
    ∃ code post, entrypoint input s = .err code post := by
  obtain ⟨code, post, run⟩ := creation_program_mismatch_error
    (buffer := Withdrawal.workspacePointer s) parsed sysvarProgram executingProgram different
  refine ⟨code, post, ?_⟩
  rw [Dispatch.creation layout opcode]
  exact run

end VaultV1.Proofs.NestedCreation
