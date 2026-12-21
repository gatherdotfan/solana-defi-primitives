# Independent audit follow-up — Solo Loan V1

Changes are based on `a9211ff79778b350489bf5d9da148cb94b88b7db` and address
L-01, L-02 and I-01 from the independent audit. Production Rust, dependencies,
network constants and Lean source are unchanged. No deployment was performed.

## Remediation

- **L-01:** A reviewed manifest requires all 31 theorem names. Every declared
  theorem still receives a dependency audit. Permanent negative controls remove
  each required declaration and require rejection. A separate temporary control
  removed repayment, delivery, refund_once, deadline_disjoint and close_split:
  the 26-theorem Lean source compiled, but the updated gate rejected all five
  missing names. The control directory was removed.
- **L-02:** The Rust validator runner checks the exact custom error and instruction
  index on every expected rejection and immediately compares all writable account
  RPC snapshots except the fee payer (whose lamports legitimately pay transaction
  fees). The transcript gate requires exactly 46 distinct confirmed/finalized
  signatures, 34 successes and the 12 reviewed failures at their exact positions.
  Missing or duplicate transactions, out-of-position failures, wrong errors and
  unconfirmed transactions fail.
  Loan, Token and ATA executables are compared byte-for-byte through RPC, with
  loader-v3 ProgramData handling. Both local-validator.sh and verify.sh invoke
  the results checker; a success marker alone no longer passes verification.
- **I-01:** Documentation now distinguishes injected initialized LiteSVM mint
  fixtures from actual local-validator mint initialization. Only the Loan program
  has the dual cdylib/rlib LTO limitation; the CPI caller is cdylib only.

## Verification executed

From `solo-loan/`, with Rustup Cargo on PATH and LAKE selecting Lean 4.36.0:

```sh
bash scripts/verify.sh
```

The full script exited 0, including its disposable local-validator run.
The first sandboxed attempt passed the in-process checks but could not bind
loopback ports. A complete rerun with local-validator permissions passed.

- Five permanent verification-gate tests passed, including all 31 individual
  theorem-removal controls and transcript corruption cases.
- Both sBPF builds, all three formatting checks and Clippy with warnings denied
  passed. The previously documented Loan LTO warning remains.
- SPL Token 3.5.0: 16/16 tests; p-token: 16/16 tests. No ignored tests.
- Lean build and 31 dependency audits passed; no custom axioms or placeholders.
- Local validator: 46 distinct confirmed outcomes, 34 successes and 12 exact
  failures. Writable-account snapshots matched on every rejection. Loan, Token
  and ATA executable comparisons passed.
- Omitting or duplicating a transaction in the actual successful transcript was
  independently rejected by the new checker.

The expected failures (one-based transaction positions) are:

| Positions | Instruction index | Custom error |
|---|---:|---:|
| 10, 17, 24, 29, 36 | 0 | 7 |
| 13, 20, 27, 32, 45 | 0 | 4 |
| 38, 40 | 0 | 9 |

Toolchains: host Rust/Cargo 1.100.0; cargo-build-sbf 4.1.0; platform-tools 1.54,
sBPF Rust 1.89.0; Lean 4.36.0; Agave validator 4.1.2. The script enforces these
versions and hash-checks its Token/ATA fixtures.

## Unchanged identities

```text
647488c9fabd720c8896ecd2495bde08a98fc8671d3acce82a128822b52b94c9  solo_loan.so
17ca2fbe67fbdc618d852d39a9a37289d160aa63d0fd6833615b4265dfeb47ad  solo_loan_cpi_caller.so
a6420cbb1f5dbb3a43dcd0b41146a6576fccafd03a6a907f4f504276c147d250  program/src/lib.rs
45d34fad2416087842e7bc9e0a0d0a848718605c4fa23e675022809efd422536  spec-lean/SoloLoan.lean
```

Reproduction writes theorem reports, validated transaction results and the verified
ELF marker under ignored `artifacts/`. No keys, ledger, toolchain or binary is
committed. The launcher stopped its validator and deleted its temporary run
folder; the separate proof-control folder was also removed.

This remains a local fixture binary, not a release artifact. Real network mint
and treasury configuration, actual Squads V4 integration, final artifact review
and the documented model-to-runtime boundaries remain outstanding. Verification
hardening does not resolve those release prerequisites. Other contracts and the
web app were not changed.
