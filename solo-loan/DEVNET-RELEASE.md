# Solo Loan devnet release candidate

Status: deployed to devnet with upgrade authority retained; SOL lifecycle passed.
USDC lifecycle and third-party USDC surplus recovery checks passed. See [deployment evidence](deployments/DEVNET.md).
The sBPF v3 candidate was verified in both profiles and explicitly approved for
devnet deployment.
Only `solo-loan/` changes are in scope. All other contracts are excluded.

## Immutable devnet identities

| Role | Public address |
| --- | --- |
| Circle devnet USDC, six decimals | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |
| Shared Solo revenue treasury | `BDk5QyqqhvhJXiKT1TLso6GcbR2GkAvs3QrAqdwquBE8` |
| Shared Solo recovery treasury | `8mW43yiChJHuK8EUvMpxDiayR8FhGdnGWKFV3DZMpyVA` |
| Existing Solo Vault deployer / intended retained upgrade authority | `7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq` |

The mint address is published in [Circle's contract address list](https://developers.circle.com/stablecoins/usdc-contract-addresses).
The fixture downloader independently verifies the devnet genesis, classic Token
ownership, initialized mint layout and six decimals against live read-only RPC.
Treasury keys were generated locally in the explicitly authorized, ignored shared
`wallets/` directory. No secret is present in this candidate or used by tests.
Keep the existing deployer key; do not generate a replacement deployment payer.
Do not revoke upgrade authority without the user's separate approval.

`program/src/network.rs` selects constants at compile time. Default `local` keeps
the previous fixture addresses; the `devnet` feature selects the table above.
There is no mutable configuration or new instruction. The lifecycle logic,
account checks, wire formats and Lean model are unchanged. Test validators still
use the repeated-byte-77 program address. The eventual deployment program ID is
not selected here; the program derives its PDAs from the runtime program ID and
does not embed its own address. Deployment must record the final program ID and
run smoke tests against that address and the audited ELF.

## Frozen candidate hashes

| Artifact | SHA-256 |
| --- | --- |
| Devnet Loan ELF | `ac7eed2dbf54b06a467611d4db89ff7fda151766b765ba33e6d80b616ca7661a` |
| Default local Loan ELF | `11b71b514c675750b1043c964f0835efec366c04f0368f8136ef24a48f5d19d6` |
| CPI caller fixture | `17ca2fbe67fbdc618d852d39a9a37289d160aa63d0fd6833615b4265dfeb47ad` |
| Real Squads V4 fixture | `97fb2a5c08e5df5e862d8354ac5b97d3587117f98c4457754ca12e30bef0664d` |

The Squads fixture is the deployed devnet program
`SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`, deployment slot `446638068`.
`fixtures/squads-devnet.json` also pins ProgramData and global configuration data.
This is an actual upstream ELF, not the mock Squads test program. See the
[official Squads V4 repository](https://github.com/Squads-Protocol/v4).

The source-module refactor changes even the local-profile ELF. Previous binary
approval is not transferred to either new hash. Build warnings disclose that the
existing `cdylib` plus `rlib` configuration disables LTO; no LTO claim is made.

## Verification evidence

Both `LOAN_PROFILE=devnet` and `LOAN_PROFILE=local` full verification runs
completed successfully (exit 0) on 2026-12-21 UTC.

Toolchains: Rust/Cargo 1.100.0, cargo-build-sbf 4.1.0, platform-tools 1.54
(sBPF Rust 1.89.0), Agave validator 4.1.2, Lean 4.36.0, Node 26.13.1,
npm 11.20.0 and Python 3.15.2.

Run both profiles as documented in `VERIFICATION.md`. Each full run includes:

- Formatting and Clippy with warnings denied, locked sBPF builds and source/ELF pins.
- 17 Rust tests for each of two pinned Token binaries, including 2,368 total
  differential comparisons and the required acceptance/rejection histogram.
- 35 Lean theorem dependency audits; no proof placeholders or custom axioms.
- Sixteen verification-gate tests, including deletion of mandatory proof declarations,
  corrupted validator transcripts and removal of required release hashes.
- 46 submitted lifecycle transactions: 34 successes and 12 exact rejections,
  with executable identity and rollback checks.
- Real Squads integration: eight completed asset/role scenarios, plus timelock
  expiry/retry; 103 submitted transactions, 97 successes and six exact rejections.
  Airdrops are setup operations and are not included in that transaction count.

The six Squads rejections are: unapproved proposal (6008), one vote insufficient
(6008), vote-only member execution (6004), nonmember execution (6005), replay of
executed proposal (6008), and timelock not elapsed (6021). All are confirmed with
error index 1 after the compute-budget instruction. Immediate full writable-account
snapshots are compared on rejection, excluding fee-payer lamport charges.

The matrix asserts exact principal, fee, repayment and collateral deltas;
permanent receipt fields; and Loan execution at CPI depth 2. Multisigs are created
with threshold two using actual Squads instructions. Vault indices 0 and 7 cover
both rent-collector layouts, and a separate index-3 vault covers the timelock.
The initial devnet run observed 912 bytes and 76,324 CU at peak; the independent
auditor later observed 83,826 CU. Generated keys and PDA derivations vary between
runs. These historical measurements are not resource caps; each run records
current measurements and enforces the transaction packet and compute budgets.

Static program lint completed with no unresolved high/critical findings. Four
critical-rule fingerprints were verified as false positives: every CPI target is
hardcoded to the System or classic Token program constant. The remaining low-level
unwrap advisory is a four-byte slice conversion after an explicit length check.
No lifecycle code was changed to silence lint.

## Remaining boundaries

This does not deploy to or submit transactions on devnet. The validator uses a
locally initialized mint at the selected mint address, not actual Circle-issued
balances. Tests cover the pinned Squads deployment and SDK, not every governance
configuration, future upgrade, browser wallet, or live cluster condition.
Cancellation, expiry, default, recovery and repayment fallback remain covered by
the existing runtime/validator suites; the real-Squads matrix focuses on create,
fund and normal repayment. Do not describe every lifecycle combination as tested
through real Squads.

Lean proofs concern the model. The differential harness is empirical correspondence
evidence, not a Rust-to-Lean refinement proof. Refinement remains a documented
assurance limitation, not a newly agreed deployment requirement. The focused release
audit, exact deployment artifact review, devnet funding/fees and post-deployment
lifecycle checks are still required. Mainnet is out of scope.

Verification launchers stop their own validators and remove their keys and ledgers.
Before handoff, temporary build outputs and test dependencies are removed from the
worktree after recording evidence. Shared wallets and unrelated worktrees are retained.


## Verification-only release-audit fixes

The ordered Squads evidence gate, early success-marker invalidation, revision and
profile binding, and complete custody/receipt assertions are documented in the
release-audit follow-up section of `VERIFICATION.md`. They address both low findings
and promote the auditor's supplemental accounting checks into permanent tests.
No production Rust, Lean, build configuration or pinned ELF hash changes.

## Final transcript-completeness follow-up

Every ordered Squads row must explicitly contain its manifest fields, including
`error: null` on success. A fixed sequence ordinal and scenario identify every
row; observed slots must be nondecreasing (same-slot transactions are valid).
Approval rows additionally bind the expected proposal index and vault index,
distinct all-permissions/vote-only voter roles, stable proposal/multisig public
identities, and observed transaction signers. Signatures must decode to 64 bytes
and be distinct. The transcript remains trusted-runner evidence, not an
independently authenticated ledger.

Sixteen gate tests include deleting each row field, the auditor's swapped
approval rows 21/22, a same-slot swap with rewritten ordinals, backwards slots,
misattributed voters/proposals and invalid signature encodings. These are
verification-only changes: production Rust, Lean sources, build configuration,
network constants and all pinned executable hashes remain unchanged.

## Live deployment compatibility discovery

The `e63b384` sBPF v0 candidate could not be deployed on 2026-12-21. Devnet
reported Solana 4.5.0 and feature `B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g`
active since slot 528768000. [SIMD-0500](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0500-disable-deployment-of-sbpf-v0-v1-v2.md)
rejects new v0/v1/v2 deployments. The audited v0 buffer matched its pin exactly,
but deployment preflight returned InvalidAccountData. No Loan executable was
created; the temporary buffer was closed and its 131,873,475 lamports returned
to the existing deployer. This reveals a boundary of genesis-loaded validator
tests: successful execution does not establish current live deployment eligibility.

The compatibility candidate explicitly builds Loan with `cargo build-sbf --arch v3`
in all three launchers and requires ELF architecture flag 3 in the release gate.
Production Rust, network constants, Lean model/proofs and the test-only caller
remain unchanged. The new candidate binary hashes are:

- Devnet: `43ec6d0bc0f48b374eee2ed85937463cbe8f06a173507edc57e00d08809195f5`.
- Local: `382c352abbd6fd13939987651a72e034fee6f78735981b00655641177bdb076b`.

Earlier audit hashes above describe the historical v0 candidate, not these new
artifacts. Both profiles must be verified, and the changed executable identity
must be accepted before deployment. No preflight or runtime feature checks may
be bypassed. The intended new program ID is
`62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`; its signer is stored only in the
ignored shared wallets directory. The reused treasury SOL accounts and USDC ATAs
were initialized in transaction
`4LHZMJVmobEyUNJEPgPWa3SDzgTc9jdc2soB6ARgr41nMMcGigxqvL12rZjLDKef5j6mEo6QJebS66nngCUBmoTC`.
Upgrade authority remains assigned to the existing deployer when a deployment
is eventually authorized; no authority has been revoked.

## Compatibility candidate verification

Both complete profiles passed at `21f7678f0e615e741f19f689af288bbef5ce11ac` on
2026-12-21 UTC. Each profile passed 34 Rust executions, 2,368 differential
comparisons with zero disagreements, 35 Lean theorem audits, 17 verification-gate
tests, 46 lifecycle transactions and 103 real Squads transactions on disposable
local validators. Formatting, Clippy and pinned binary checks passed.
Production Rust and Lean files are unchanged from `e63b384`. These results do not
constitute live devnet lifecycle verification or an independent audit of the new
executable. The historical v0 release was merged and pushed to main at
`5fbc4c795649f470a3d86b642bdf3bfedb14bb59`; the v3 candidate awaits a release decision.
