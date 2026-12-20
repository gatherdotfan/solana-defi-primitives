# Independent follow-up review

## Remaining boundaries

The original Lean model represents authorization, canonical PDA, ownership, rent,
layout checks and valid creation through premises. Conservation and confinement
are valid theorems about its transition relation, not evidence that Rust's
ordered validation implements that relation. A stronger model should make the
instruction/state decoding and ordered validation executable, prove successful
handler execution implies the intended guards, and connect serialized state
immutability to the modeled handler. Even then Rust-to-Lean, compiler/sBPF,
canonical PDA syscall, rent syscall, Token implementation, transaction-runtime
and deployment identity remain explicit boundaries unless separately proved.

## Local-validator acceptance assertions sent to runtime auditor

- Capture vault/caller/token ELF hashes and executable identities and all relevant
  transaction signatures. Use a fresh loopback ledger with real mint/token account
  initialization; no RPC-injected token state.
- Assert canonical PDA/configuration and exactly 180 immutable state bytes.
- Track donor, custody and recipient token balances before/after deposit, partial
  and full withdrawal to zero. Exclude fee payer SOL from conservation.
- Reject unauthorized, zero and insufficient withdrawals; compare state bytes,
  token balances and account metadata after failure.
- Execute two withdrawals in one transaction where the first is valid and the
  second fails; verify a landed failed transaction via metadata, not merely a
  simulation/preflight rejection, and assert first-instruction changes reverted.
- Include freeze/thaw and PDA-owned ATA lifecycle where practical.
- Use confirmed/finalized read-consistent snapshots and record loader state;
  local execution is not public-cluster deployment or authority revocation.

New follow-up implementation review pending file availability; no execution or
production changes performed by this review lane.

## New implementation review

Reviewed expanded SoloSplVault.lean: balance-range preservation, trace conservation,
ledger/transition correspondence, explicit 180-byte encoder length, serialized
configuration immutability and creation-signature-premise extraction are meaningful
additional model theorems. They do not establish executable decoding/check ordering
or Rust correspondence. The raw-array/integer key correspondence disclaimer is
accurate. Creation's remaining external runtime predicates still need to cover all
pairwise-distinct keys and recipient token-owner separation.

Reviewed local-validator launcher and initial example. Loopback-only RPC, explicit
CLI configuration, fresh disposable keys/ledger, no cloning or remote URLs and
PID-scoped cleanup are appropriate. skipPreflight plus confirmed signature-status
checking establishes landed failures rather than simulation-only failure.

Corrections requested before claiming full evidence: assert rollback failed at
instruction index 1 with InsufficientFunds, not merely any error; verify RPC vault
owner/executable/data against the genesis ELF argument; actually emit the passed
results.json; verify state after each rejection and decode expected configuration.
These were sent to runtime auditor/root for implementation; no edits to their files.
