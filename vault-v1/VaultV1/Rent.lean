import VaultV1.Layout
import LeanSVM.Input

open LeanSVM

namespace VaultV1

/-- Exact binary64 encodings used by `solana-rent`'s on-chain integer paths. -/
abbrev rentThresholdOne : UInt64 := 0x3ff0000000000000
abbrev rentThresholdTwo : UInt64 := 0x4000000000000000

/-- These bounds are the official `solana-rent` 4.5.0 bounds, valid for every
permitted account length (up to 10 MiB). This Vault's fixed length is 144 bytes.
The upstream on-chain implementation supports thresholds 1.0 and 2.0 and panics
for other threshold bit patterns; we return `unsupportedSysvar` instead.
No constant lamport rate or constant rent reserve is assumed. -/
abbrev rentRateBoundOne : UInt64 := 1759197129867
abbrev rentRateBoundTwo : UInt64 := 879598564933

/-- Exact integer adapter for the supported native rent API. The arguments are
read from the authentic rent syscall by `vaultReserve`; neither is instruction
data. The factor 128 is Solana's `ACCOUNT_STORAGE_OVERHEAD`.

Reference: solana-rent 4.5.0 `minimum_balance_unchecked` and `try_minimum_balance`.
This function intentionally has no floating-point fallback and no parameter
default. A future network using a different threshold cannot silently lower the
reserve: creation/withdrawal fail. An immutable existing Vault cannot be repaired
by deploying a separate program; its withdrawal liveness depends on the network
retaining a supported policy. -/
@[inline] def reserveFromParams (rate threshold : UInt64) : SolanaM UInt64 := do
  if threshold == rentThresholdOne then
    SolanaM.require (rate <= rentRateBoundOne) Err.unsupportedSysvar
    checkedMul64 (stateSize + 128) rate
  else if threshold == rentThresholdTwo then
    SolanaM.require (rate <= rentRateBoundTwo) Err.unsupportedSysvar
    checkedMul64 (2 * (stateSize + 128)) rate
  else
    SolanaM.fail Err.unsupportedSysvar

/-- Read the current authentic Rent sysvar into caller-owned stack scratch and
compute its minimum for the exact Vault state size. The syscall, not a passed
account or caller argument, supplies the policy. -/
@[inline] def reserveFromSysvar (buffer : Ptr) : SolanaM UInt64 := do
  let rc <- getRent buffer
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let rate <- loadU64 buffer 0
  let threshold <- loadU64 buffer 8
  reserveFromParams rate threshold

/-- Preserve a live account even under a supported zero-rent policy. -/
@[noinline] def retainedReserve (raw : UInt64) : UInt64 :=
  if raw == 0 then 1 else raw

/-- Public internal adapter retains the larger of the current rent minimum and
one lamport. Its only memory mutation is a 24-byte stack buffer; it never writes
to the Vault or any other account. -/
@[inline] def vaultReserveAt (buffer : Ptr) : SolanaM UInt64 := do
  let raw <- reserveFromSysvar buffer
  pure (retainedReserve raw)

/-- Standalone adapter, sharing the same buffer-taking implementation. -/
@[noinline] def vaultReserve : SolanaM UInt64 := do
  let buffer <- stackAlloc 24
  vaultReserveAt buffer

end VaultV1
