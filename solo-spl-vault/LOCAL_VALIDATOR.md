# Local-validator verification

Run from the audit worktree root:

```bash
export PATH="/opt/homebrew/opt/rustup/bin:$PATH"
solo-spl-vault/scripts/local-validator.sh
```

Requires solana-test-validator, solana-keygen, cargo-build-sbf, Rust, curl and
Python 3. Default RPC is `http://127.0.0.1:20899`; `SOLO_VALIDATOR_PORT` selects
another unused local port. No cluster URL is accepted. The launcher creates an
isolated CLI configuration, disposable keys and fresh ledger under ignored
`artifacts/local-validator.*`, checks ports, loads the vault ELF into genesis as
an immutable loader-v2 account, and loads the pinned original classic Token ELF
into genesis. No deployment transaction is sent. No remote cluster, account clone
or user's Solana CLI configuration is used. The launcher stops its own validator
PID on success or failure. Ignored local ledger/key files are retained for diagnosis;
they are disposable local-test keys, not wallet credentials.

## Version-2 owner-check lifecycle

The current runner checks 21 landed transactions: 13 successes and eight expected
failures. In addition to the original lifecycle below, it changes the recipient
owner using real SetAuthority, verifies `RecipientOwnerMismatch` (21) for both
primary and backup, restores the original owner, then completes both withdrawals.
It also executes SetAuthority plus withdrawal in a single transaction and checks
that failure at instruction 1 rolls back both operations. State and destination
snapshots are compared immediately after every rejected transaction, including
vault, custody, recipient and donor account data, lamports and metadata. Frozen
custody must return error 10. The launcher requires 21 distinct confirmed/finalized
transaction signatures.

See [current verification evidence](audit-notes/recipient-owner-followup.md). The latest
run's disposable keys and ledger were removed after stopping its validator;
compact evidence is retained. The launcher itself retains failed-run files for
manual diagnosis and cleanup.

## Historical version-1 executed result

Agave test-validator 4.1.2; cargo-build-sbf 4.1.0 / platform-tools v1.54. The compiled
vault is the unchanged c606994 ELF. RPC checks compare its executable flag, loader
owner and complete data against the local ELF. For Token, the runner follows the
loader-v3 ProgramData pointer and compares the embedded executable bytes against
the pinned original SPL Token 3.5.0 artifact. This validates local executable
identity; it makes no claim about public-cluster deployment or authority revocation.

**16 landed transactions passed their expected assertions: 11 succeeded and five
failed with their exact expected custom errors.** Signatures and confirmed status
are recorded. Negative submissions use skipPreflight and await confirmed/finalized
status; these are committed failed transactions, not simulation-only rejections.

Coverage:

- Actual mint allocation/InitializeMint2 and regular token-account allocation/
  InitializeAccount3. No injected mint or token-account snapshots.
- Actual MintTo and third-party transfer of 100 tokens into custody.
- Prefunded canonical vault creation with primary and backup signatures.
- Unauthorized signer (`Custom(15)`), zero amount (`Custom(16)`), insufficient
  balance (`Custom(19)`) and frozen custody (`Custom(10)`) rejection.
- Two-instruction atomic rollback: first withdrawal is valid, second fails at
  **instruction index 1**, `Custom(19)`; custody, recipient and state are unchanged.
- Actual freeze and thaw, then primary 40-token and backup 60-token withdrawals.
- Final custody 0, recipient 100, donor 0; immutable state bytes.

Evidence: [local-validator.log](audit-evidence/local-validator.log),
[local-validator-results.json](audit-evidence/local-validator-results.json), and
[local-validator-versions.txt](audit-evidence/local-validator-versions.txt).
The launcher generates `results.json` from its own successful lifecycle log and
checks the expected transaction/success counts. Full validator logs and ledger are
retained in the run directory printed in the log.

## Complementary proof and integration gate

`scripts/verify.sh` remains the lighter in-process gate: both Token implementations,
35 tests each, formatting/Clippy for all targets (including the local-validator
example), sBPF builds and all 19 Lean theorem audits. Version-1 historical evidence is
[strengthened-verification.log](audit-evidence/strengthened-verification.log);
current results are in [recipient-owner-v2.md](audit-notes/recipient-owner-followup.md).
The local-validator gate is separate because it requires binding local ports and
starting a validator. Run both for this verification scope.

## Remaining boundaries

Local-validator coverage is a focused lifecycle, not a repetition of every LiteSVM
adversarial case. The validator run uses original SPL Token; the in-process matrix
also covers p-token. The new Lean results are model proofs: runtime authentication,
SPL semantics, Rust-to-model decoding/encoding correspondence and compiler
refinement remain external. No public deployment, public deployed-ELF comparison,
upgrade-authority transaction/revocation, live network resilience or exhaustive
state-space proof was performed.
