import VaultV1.Proofs.MachineCpiPremises
import LeanSVM.Verify.World
open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.MachineCpiHost
open Create

/-- The SDK's authentic top-level native CPI environment. This is a statement
about the modeled serializer/runtime; correspondence with a deployed Agave
configuration remains a separate external boundary. -/
structure NativeHost (s : SvmState) : Prop where
  native : s.cpiHandler = defaultCpiHandler
  baseline : s.cpiBaselineMem = none
  linked : s.linkedCalleeProgs = []
  returns : s.cpiReturnDataHandler = fun _ _ => none

/-- Authentic top-level SDK transaction serialization constructs every host
premise required by the native System CPI spill theorem. -/
theorem serialized (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (program : Pubkey) (ix : ByteArray) : NativeHost (serializeTx c metas signers ix program) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem memory_update (s : SvmState) (mem : Ptr → UInt8) (host : NativeHost s) :
    NativeHost {s with mem := mem} := ⟨host.native, host.baseline, host.linked, host.returns⟩

theorem write_bytes (s : SvmState) (addr : Ptr) (bytes : List UInt8)
    (host : NativeHost s) : NativeHost (s.writeBytes addr bytes) := by
  induction bytes generalizing s addr with
  | nil => simpa only [SvmState.writeBytes] using host
  | cons b bs ih =>
    simp only [SvmState.writeBytes]
    exact ih (s.writeU8 addr b) (addr + 1)
      (by simpa only [SvmState.writeU8] using memory_update s _ host)

/-- Rent reads may update the output bytes but preserve every native CPI host
configuration field. -/
theorem rent {s t : SvmState} {out rc : Ptr}
    (host : NativeHost s) (run : sysGetRent out s = .ok rc t) : NativeHost t := by
  unfold sysGetRent at run
  split at run
  · cases run
    exact host
  · split at run
    · cases run
    · cases run
      exact write_bytes s out s.rent.toBytes host

private theorem pda_result {s t : SvmState} {address bump rc : Ptr}
    {result : Option (List UInt8 × UInt8)}
    (host : NativeHost s)
    (run : applyPdaResult address bump s result = .ok rc t) : NativeHost t := by
  cases result with
  | none =>
    cases run
    exact host
  | some pair =>
    rcases pair with ⟨digest, byte⟩
    simp only [applyPdaResult] at run
    split at run
    · cases run
    · cases run
      exact write_bytes (s.writeU8 bump byte) address digest
        (by simpa only [SvmState.writeU8] using memory_update s _ host)

private theorem pda_decoded {s t : SvmState} {program address bump rc : Ptr}
    {seeds : Option (List UInt8)}
    (host : NativeHost s)
    (run : tryFindPdaDecoded program address bump s seeds = .ok rc t) :
    NativeHost t := by
  cases seeds with
  | none => cases run
  | some bytes =>
    simp only [tryFindPdaDecoded] at run
    exact pda_result host run

/-- Successful PDA derivation preserves the native CPI handler, baseline and
linked-program configuration, including both found and no-bump results. -/
theorem pda {s t : SvmState} {seeds count program address bump rc : Ptr}
    (host : NativeHost s)
    (run : sysTryFindProgramAddress seeds count program address bump s = .ok rc t) :
    NativeHost t := by
  unfold sysTryFindProgramAddress at run
  split at run
  · cases run
  · split at run
    · cases run
    · split at run
      · cases run
        exact host
      · exact pda_decoded host run

/-- A successful actual CPI retains the native caller's trusted handlers and
absent baseline, despite changing transaction allocation and return-data fields. -/
theorem syscall {s t : SvmState} {ip ap al sp sl rc : Ptr}
    (host : NativeHost s) (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) : NativeHost t := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run
                refine ⟨host.native, ?_, host.linked, host.returns⟩
                simp only [host.baseline, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- Actual seed/PDA preparation only writes memory and preserves host provenance. -/
theorem signing (buf : Ptr) (s : SvmState) (recipient : Ptr) (digest : List UInt8) (bump : UInt8)
    (host : NativeHost s) : NativeHost (signingState buf s recipient digest bump) := by
  rw [signing_only_mem]
  exact memory_update s _ host

theorem allocation (s : SvmState) (system vault seeds buffer : Ptr) (host : NativeHost s) :
    NativeHost (allocationState s system vault seeds buffer) := by
  rw [allocation_only_mem]
  exact memory_update s _ host

theorem assignment (s : SvmState) (system vault pid seeds buffer : Ptr) (host : NativeHost s) :
    NativeHost (assignmentState s system vault pid seeds buffer) := by
  rw [assignment_only_mem]
  exact memory_update s _ host

/-- Host provenance at Assign follows from the actual earlier Allocate call. -/
theorem after_allocate (s t : SvmState) (system vault seeds buffer : Ptr)
    (host : NativeHost s)
    (run : allocateVault system vault seeds buffer s = .ok () t) : NativeHost t := by
  exact syscall (allocation s system vault seeds buffer host) ((allocate_ok_iff ..).mp run).2

end VaultV1.Proofs.MachineCpiHost
