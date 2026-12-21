# Internal audit of Solo Loan candidate

## Scope and method

Reviewed the source, specification and compiled local candidate on branch `codex/solo-loan` after the design commit `48bc769`. The first full run covered an earlier candidate. Review of serialized account invariants then found two invalid account states. I reproduced both with defensive LiteSVM byte injection, added state checks and regression tests in `d740cafd`, then rebuilt and reran the full gate. The latest full gate passed for ELF SHA-256 `647488c9fabd720c8896ecd2495bde08a98fc8671d3acce82a128822b52b94c9`. The exact reviewed source revision is `d740cafd80cd4b62d6f8af869cc7a0bbd69bfdbb`; the later documentation commit does not change compiled source. An independent audit of `a9211ff` subsequently reproduced local verification and identified verification-gate weaknesses; see `AUDIT-FOLLOWUP.md` for their remediation.

## Confirmed finding and fix

The initial live-state decoder accepted a zero rent payer, and the terminal decoder accepted a receipt that named the loan PDA itself as the rent payer. Normal creation requires a distinct signing payer, so these states were unreachable without account corruption or an injected test state. Acceptance weakened defensive validation and could let a corrupted receipt direct a refund to the program account. The implementation now rejects either state. The `malformed_state` regression checks those cases, selected other corruptions, rollback and identity checks. This is a bounded defensive result, not a claim that arbitrary corruption is recoverable.

## Reviewed attack surfaces

- Every loan identity is derived from borrower and ID. Terminal receipt preservation blocks reinitialization. Lender binding occurs once, and all stored destinations are checked before movement.
- Fee is ceil(P/100), debited on top of full principal. Repayment moves exactly R before strict maturity. Default moves collateral at or after maturity. Payment and collateral delivery are atomic in both direct and fallback paths.
- Wrong-owner lender USDC ATA is tested by a real Token authority change, not by state injection. Full R enters ATA(H) and remains protected until delivery to the restored canonical lender ATA. Freezing the account blocks the relevant path and cannot trigger collateral release.
- Surplus sweep subtracts live collateral, pending repayment, state minimum rent and pending refund as applicable. Rent and token account closure have fixed destinations. Donations never count as funding or repayment.
- Nested CPI tests check signer derivation and runtime privilege enforcement. Squads derivation uses a mock program with pinned layout. Real Squads policy and instruction behavior remain an integration gate.

## Unresolved release findings

1. The source constants use a local test mint and local treasury identities. This binary must not be deployed as a live USDC loan program. Network values and a network-specific build manifest are pending.
2. Squads authentication checks the pinned program owner, PDA and selected account fields. A mocked Squads CPI tests derivation, but a real Squads V4 end-to-end execution has not been run. A release must pin and test the actual Squads binary and review the current account schema.
3. Lender or borrower account owner changes, issuer freezes, absent ATAs or network outages can block settlement. The wrong-owner fallback addresses only the stated lender USDC case. Pending repayment can stay locked indefinitely if the lender cannot restore a valid account.
4. The Lean proof is over an abstract state machine. Rust and ELF behavior are supported by finite compiled tests, with no formal refinement proof.
5. Only the Loan program crate defines both `cdylib` and `rlib`, which disables its LTO in cargo-build-sbf. The CPI caller is `cdylib` only. Freeze the final release artifact only after reviewing size and reproducibility.

## Final evidence

The verification script records the exact ELF hashes, Token fixture hashes, 31 Lean theorem reports and a loopback validator pass under ignored `artifacts/`. These are generated evidence and are not committed. `VERIFICATION.md` describes how to reproduce them. No keys, ledger, toolchain or ELF is committed. A fresh verification run is required after any source, dependency, compiler or network-constant change.
