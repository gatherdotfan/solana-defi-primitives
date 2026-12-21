# Solo Loan devnet deployment

Deployed 2026-12-21 from candidate `3deb3e8`, using the exact ELF verified at
`21f7678f0e615e741f19f689af288bbef5ce11ac`.

- Program: `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`
- ProgramData: `AQrUP9Yv2LqtvWgHK5qeBL164PWyZXX6FyvMG2AUKD2n`
- Retained upgrade authority: `7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq`
- Deployment slot: 535490310
- ELF SHA-256: `43ec6d0bc0f48b374eee2ed85937463cbe8f06a173507edc57e00d08809195f5`
- [Deployment transaction](https://explorer.solana.com/tx/5ajY1LG5L9z5mBbFtrNhhqSMpPtsjLZmYigJxTSystpAWBDS6kiQTzaL3sfV74hxSVvNKoJub5HRDCSfpcwKaFfq?cluster=devnet)

Live SOL lifecycle passed: 25 confirmed transactions, 19 successes and
6 expected rejections. Checked creation, funding and fee deltas, repayment,
cancellation, expiry, default, surplus recovery, terminal receipts and rent
refunds. Rejections covered wrong terms, wrong cancellation identity, premature
expiry, repeated funding/repayment and late repayment; watched account snapshots
were unchanged. Each transaction was simulated before submission.

A public RPC HTTP 429 interrupted the runner after the donation was submitted.
Its recorded signature was independently confirmed before resuming the same loan;
no duplicate donation or replacement loan was submitted. Requests were paced.

The full on-chain ProgramData ELF matched the verified artifact byte-for-byte;
the upgrade authority was retained and the deployment buffer is closed. Remaining
test-wallet SOL was returned before deleting both temporary keys. Four permanent
loan receipts remain as designed, retaining their rent reserves. Reusable shared
wallets and the program signer were preserved outside Git.

USDC lifecycle and third-party surplus recovery checks passed; see the follow-up below. Real Squads
coverage was exercised on local validators in both full verification profiles,
not against the live devnet deployment. This is a devnet testing deployment, not
a mainnet release or an independent audit of the new sBPF v3 executable.

[Public transaction and on-chain evidence](devnet-v3-2026-12-21.json). No other
contract was deployed, modified or had its authority changed.

## Live USDC and third-party recovery follow-up

All three USDC-involving asset pairs passed create, fund, repay, exact balance
and fee assertions, receipt checks, rent refunds and applicable empty custody
closure. Incorrect terms and repeated funding/repayment were rejected with
unchanged watched-account snapshots.

A separate third-party wallet deposited 5,000 USDC base units into an Active
loan custody ATA and 7,000 units after repayment. Permissionless selector-1
sweeps credited exactly those amounts to the fixed recovery treasury ATA.
The active loan's 20,000-unit pledged collateral was preserved, then returned
to the borrower during repayment. Loan state bytes and lamports were unchanged
by both sweeps. Redirection to the depositor's ATA rejected with error 4;
second sweeps without surplus rejected with error 11 and preserved snapshots.
This covers canonical supported USDC only. Unsupported mints have no recovery
guarantee. Repayment fallback-custody surplus was not part of this live follow-up.

All remaining participant USDC and SOL were returned to the deployer, temporary
ATAs were closed, and all five temporary participant keys were removed after
zero-balance checks. Four additional permanent receipts remain with rent as
designed. Final deployer USDC: 19.9878; revenue treasury: 0.0002; recovery treasury:
0.012. Together these account for the original 20 USDC. The deployed ELF and
upgrade authority were rechecked unchanged.

USDC matrix: {'total': 34, 'successes': 25, 'rejections': 9}. Third-party recovery: {'total': 22, 'successes': 19, 'rejections': 3}.

[Complete public transaction evidence](devnet-usdc-recovery-2026-12-21.json).
