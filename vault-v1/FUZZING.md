# Compiled-contract fuzz testing

The recorded 2026-12-14 campaign **passed 1,360,128 generated transactions**:
365,393 expected successes and 994,735 expected rejections. Of those transactions,
1,307,667 invoked Vault; the rest were native deposits whose resulting custody
invariants were checked. All 320 unique campaign/seed combinations completed,
with no compiler warnings, skipped campaigns or invariant failures.
See the [hash-bound report](audits/fuzz-2026-12-14/report.json) and
[complete run log](audits/fuzz-2026-12-14/run.log).

Run `python3 scripts/fuzz.py` from this directory. The default campaign executes
1,360,128 generated transactions across 64 reproducible seeds against the exact
on-disk `build/vault-v1.so`. It uses randomized and systematic property tests in
LiteSVM, with signature verification enabled. This is not a coverage-guided
fuzzer or an exhaustive exploration of every possible transaction.

The campaign complements the Lean proofs and the separate real-Squads integration
test. Its multisig accounts are authenticated-schema fixtures; it does not execute
Squads for each generated case.

## Campaigns

| Campaign | Transactions per seed | Checks |
| --- | ---: | --- |
| Reachable transaction sequences | 16,384 | Deposits, zero/partial/full withdrawals, all original authorities, overdraws, unsigned/unregistered requests, destination changes, account aliasing, writable flags, reinitialization, and atomic multi-instruction rollback |
| Instruction bytes and account metas | 2,048 | Truncated/extended/random data, opcodes, amounts, account count/order, authority and destination substitutions, and privileges |
| Creation and Squads layout mutations | 2,048 | Threshold, configuration authority, members, discriminator, owner, canonical addresses and bumps, both rent-collector layouts, truncation, invalid option tags, prefunding and current wallet time locks |
| Arithmetic boundary matrix | 245 | Balances below/at/above reserve, zero/full/excess amounts, 32-bit and 64-bit limits, and recipient overflow |
| Exhaustive permission masks | 527 | All 512 triples of known permission bits, plus each of five unknown bits in each member slot |

Creation cases also exercise a preceding native deposit and successful
initialization followed by a failing withdrawal. These check the actual current
instruction index in the Instructions sysvar and transaction-wide rollback.

Every generated transaction checks its expected success or rejection. Rejections
must be an allowed program error at the intended instruction index; account-load,
signature, fee, blockhash, memory, compute-budget and runtime conservation failures
cannot count as expected rejection. Exact Vault invocation logs are required.
Multi-instruction cases additionally require the first instruction to finish.

The oracle checks exact account state for the Vault, recipient, multisig, all three
registered keys and outsider. Only the specified lamport changes are permitted.
Successful creation checks every state byte; stateful sequences check reserve,
immutable data and exact aggregate deposit/withdrawal accounting after each step.
The fee payer is separate and is not included in the custody conservation equation.

Creation, arithmetic and policy mutation cases deliberately install isolated
boundary fixtures. They do not claim those mutated states are reachable through
the public contract. The stateful campaign starts with actual Vault creation and
uses only runtime-executed transactions thereafter.

## Evidence and replay

Each run writes `build/fuzz/<timestamp>-<unique-id>/run.log` and `report.json`.
The report pins the ELF, harness, runner and dependency lockfile hashes; records
every seed, input-class count, actual Vault-executing transaction count and maximum
observed compute usage; and fails if an input or artifact changes during the run.
Rust compilation uses `-Dwarnings` and locked, offline dependencies. Failed and
incomplete runs retain their evidence and return a nonzero exit code.

To replay one reported decimal seed with the same sequence lengths:

```
python3 scripts/fuzz.py --seeds 1 --seed <decimal-seed> --steps 16384 --mutations 2048
```

Failures include campaign, seed and case context. The sequence can be replayed
from its beginning; this harness does not implement automatic failure shrinking.
For a quick development run:

```
python3 scripts/fuzz.py --seeds 2 --steps 256 --mutations 256
```

These campaigns use the pinned LiteSVM default rent policy. Zero-rent behavior
is covered by a separate regression test. They do not establish coverage of every
future runtime feature, rent policy, nested CPI path, or deployed Squads revision.
Larger test counts do not replace the remaining source-to-artifact proof obligations.

The recorded run took 973.34 seconds. Its maximum observed transaction compute
usage was 24,882 units; this is a measured maximum for the tested cases, not a
universal proved compute bound.
