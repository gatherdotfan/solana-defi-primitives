# Solo Loan on devnet

This is a record of a test deployment. It is not an approval for production and not a security certificate. The
upgrade authority was kept, so the program can still change. Check the present state on the network.

| Field | Value |
| --- | --- |
| Program | `8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K` |
| ProgramData | `Chw2X8vq73HEcNr6kuD42tago312pKjQuhKLzunqThUA` |
| Recorded upgrade authority | `7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5` |
| Fee treasury on devnet | `7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5` |
| USDC mint on devnet | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |
| Deployment slot | `536509695` |
| Size | 34,408 bytes |
| SHA-256 | `e0f6c563c113b039924fe257800e1f214e2d81fa09c65e9ba413c16005fc7a9a` |

[Program on Explorer](https://explorer.solana.com/address/8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K?cluster=devnet)

## Build the same file

With Rust 1.100.0 and cargo-build-sbf 4.1.0, from the folder `solo-loan`:

```sh
(cd program && cargo build-sbf --arch v3 --tools-version v1.56 -- --features devnet --locked)
shasum -a 256 program/target/deploy/solo_loan.so
solana program dump -u devnet 8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K devnet.so
shasum -a 256 devnet.so
```

Both hashes must be the one above. So far this was done on macOS with Apple Silicon only. The **Verify** page of the
web app compares the program on the network with the same hash. See
[LOAN-EVIDENCE.md](../../web-app/LOAN-EVIDENCE.md). Equal hashes show that the files are the same. They do not show that
the program is safe.

The previous loan program, `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`, and its record are in the
[history of this repository](https://github.com/gatherdotfan/solana-defi-primitives/blob/399b000/solo-loan/deployments/DEVNET.md).
