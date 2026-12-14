# Vault V1

Work in progress. This is not a deployable or fully verified program yet.

See [the exact ABI](SPEC.md), [verification status and commands](VERIFICATION.md),
and [the independent review](audits/independent-review-2026-12-14.md).
The [fuzz-testing guide](FUZZING.md) documents the reproducible compiled-contract campaigns.
The release command treats every compiler/proof gap as a failing gate.

The source of truth is the locally maintained whitepaper at
`docs/DeFi_Infrastructure_Whitepaper.pdf`, excluded from Git. The repository's
[specification](SPEC.md) documents the implemented behavior.
Each primitive has its own directory. All Vault code, proofs, tests, build
instructions and audit records belong here. The lean-svm source stays outside
the project, currently in `/tmp/vault-compiler-extension.syCtoH/lean-svm`, based on
`45d738cfaafb16bf3f74604a7d660484d5b3a554` with the local proof extension pinned
in [the toolchain manifest](toolchain/lean-svm.json). The original checkout is
unchanged. [Toolchain instructions](toolchain/README.md) explain the extension
and its remaining proof obligations.

## Accepted behavior

- Native SOL; one canonical vault per fixed Squads custody address per deployment.
- All three distinct regular keys authorize creation; any one original key
  authorizes withdrawals. This does not become owner-wallet authorization.
- Each withdrawal specifies an exact lamport amount and pays only the fixed owner.
- Full withdrawal preserves account storage reserves. No closure or reinitialization.
- No key rotation, recipient change, external spending delegation, fees or administrator.
- Existing Squads multisigs are supported. No fresh-account or atomic-setup requirement.
- Current Squads account eligibility is checked. Historical spending limits and
  approvals are outside the Vault's guarantees; recipient-wallet policy is external.
- Production upgrade authority must be permanently revoked.

## Completion gates

Every gate remains open until its concrete evidence is recorded. In particular,
compiling a model does not establish a theorem about the emitted program.

1. Reviewed, complete instruction and account specification reflected in the whitepaper.
2. Real creation and withdrawal handlers, with malformed-input rejection.
3. Kernel proofs for validation, authorization, exact destination/balance effects,
   reserve handling, immutable state, unique identity and repeated transaction traces.
4. Constructive successful execution and rejection witnesses; no circular assumptions.
5. Axiom census and proof hygiene: no admitted goals or custom axioms.
6. Certified exact ELF, source correspondence and named remaining runtime boundaries.
7. Local runtime tests against that ELF, including actual Squads account integration.
8. Repeated read-only reviews, fixes, and regression evidence for every finding.
9. Reproducible build and release checks. No production deployment is authorized here.

Lean 4.36.0 was found at
`/private/tmp/percolator-review.Zb0ZXg/lean-4.36.0-darwin_aarch64/bin`.
No additional Lean installation is needed.
