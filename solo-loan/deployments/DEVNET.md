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

USDC lifecycle checks await funding and have not run on devnet. Real Squads
coverage was exercised on local validators in both full verification profiles,
not against the live devnet deployment. This is a devnet testing deployment, not
a mainnet release or an independent audit of the new sBPF v3 executable.

[Public transaction and on-chain evidence](devnet-v3-2026-12-21.json). No other
contract was deployed, modified or had its authority changed.
