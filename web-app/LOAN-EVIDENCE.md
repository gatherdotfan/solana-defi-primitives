# Solo Loan deployment evidence

On **Verify** (`/verify`), open **Check deployment**. This performs a read-only check on demand. No loan list, wallet, signature, metadata upload or external verification service is needed to compare the program.

The page compares the live bytes with the **recorded hash**. In the evidence build, it also compares them with a program that was freshly compiled from the pinned source. The rebuild and the live check have different times. The page shows both, and links to the pinned source.

## Reproduce the web checks

`npm run build:verify` rebuilds Solo Loan from its pinned commit and puts the result into the web build. To rebuild the program without the web app, see [below](#rebuild-solo-loan-v2). Review the build inputs before running any code, and use an isolated build host. You need:

- a full Git checkout that contains the pinned commit;
- `rustc` and `cargo` 1.100.0 through Rustup, and `cargo-build-sbf` 4.1.0, all on PATH;
- platform-tools v1.56 in `~/.cache/solana/v1.56`. Its compiler must be `rustc 1.89.0-dev (e57530ef2 2026-08-14)`;
- the locked crates in the Cargo cache, because the rebuild works offline.

The last two can be downloaded once, from `solo-loan/program`, with `cargo build-sbf --install-only --tools-version v1.56` and `cargo fetch --locked`. Then, from `web-app`:

```sh
npm ci --ignore-scripts
npm run check
npm run test:browser
npm run build:verify
```

`npm run check` makes an ordinary build, so run `npm run build:verify` last. Then start the normal server with a dedicated loopback PORT and matching APP_ORIGIN. There is no request-time compilation.

The evidence build checks the Git tree of the program, the hash of Cargo.lock and the tool versions. It compiles in a new private temporary directory, with the recorded command, and checks that the result is an sBPF v3 file. The build tool also writes a new keypair file there. Nothing reads it, and the directory is deleted at the end, also after an error. Only public values go into the web build: source, tool names, size, hash and time.

Missing history, tools or crates, or other tool versions, stop the build. Never publish output from a failed build. If the program compiles to a different hash, the page shows a discrepancy. The ordinary build never contains a rebuild, even after an evidence build. CI packages the ordinary build.

## Solo Loan v2 identity

The app keeps these values in `src/loan-release.ts`. They are a record of one deployment, not a result of a check.

| Field                      | Value                                                                           |
| -------------------------- | ------------------------------------------------------------------------------- |
| Program                    | `8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K`                                  |
| ProgramData                | `Chw2X8vq73HEcNr6kuD42tago312pKjQuhKLzunqThUA`                                  |
| Recorded upgrade authority | `7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5`                                  |
| Deployment slot            | `536509695`                                                                     |
| Executable size            | 34,408 bytes                                                                    |
| Executable SHA-256         | `e0f6c563c113b039924fe257800e1f214e2d81fa09c65e9ba413c16005fc7a9a`              |
| Cargo.lock SHA-256         | `3288f77bec1d4e7d2f9a8011a082544a5ff31a0bdb383b15c61ac68a6b7a8718`              |
| Recorded tools             | Rust/Cargo 1.100.0, cargo-build-sbf 4.1.0, platform-tools v1.56                 |
| Recorded build command     | `cargo build-sbf --arch v3 --tools-version v1.56 -- --features devnet --locked` |

This is a test version. The upgrade authority was kept, so the program can still change.

## Rebuild Solo Loan v2

The pinned source is commit [`a8813731`](https://github.com/gatherdotfan/solana-defi-primitives/tree/a8813731500b4f62c8559af7fb554138b5c803c0/solo-loan/program), Git tree `7d124a3242598446dc1a5078d2dbe476ec86dfe5`. Inspect it first. Then, with the recorded tools, from a full checkout:

```sh
set -eu
rev=a8813731500b4f62c8559af7fb554138b5c803c0
test "$(git --no-replace-objects rev-parse "$rev:solo-loan/program")" = 7d124a3242598446dc1a5078d2dbe476ec86dfe5
work=$(mktemp -d)
git --no-replace-objects archive "$rev" solo-loan/program | tar -xf - -C "$work"
cd "$work/solo-loan/program"
shasum -a 256 Cargo.lock
cargo build-sbf --arch v3 --tools-version v1.56 -- --features devnet --locked
wc -c target/deploy/solo_loan.so
shasum -a 256 target/deploy/solo_loan.so
```

The size and the hash must be the ones in the table. So far this was done on macOS with Apple Silicon only. Delete the temporary folder afterwards.

Older commits of the `solo-loan` folder hold the previous program, `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`. Do not use them to review this one. The rebuild instructions of the previous program are in the [older version of this page](https://github.com/gatherdotfan/solana-defi-primitives/blob/91524d16306d6b1bc53b6acaf02fdef3f09cb7bf/web-app/LOAN-EVIDENCE.md).

## Solo Loan v2 live comparison

Check the [Solana loader-v3 layout](https://docs.rs/solana-loader-v3-interface/latest/src/solana_loader_v3_interface/state.rs.html), [upgrade behavior](https://solana.com/docs/core/programs/program-deployment) and [batch account method](https://solana.com/docs/rpc/http/getmultipleaccounts) separately. A reviewer can repeat the following through an independent endpoint.

1. Require getGenesisHash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`. Derive ProgramData under `BPFLoaderUpgradeab1e11111111111111111111111` from the raw 32-byte program key. Fetch [Program](https://explorer.solana.com/address/8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K?cluster=devnet), [ProgramData](https://explorer.solana.com/address/Chw2X8vq73HEcNr6kuD42tago312pKjQuhKLzunqThUA?cluster=devnet) and Clock `SysvarC1ock11111111111111111111111111111111` in one finalized base64 getMultipleAccounts call. Use at least slot 536509695 and do not accept regressions.
2. Both loader accounts must belong to loader-v3. Require a 36-byte executable Program with little-endian u32 tag 2 and its 32-byte pointer equal to the PDA. Require non-executable 34,453-byte ProgramData with u32 tag 3, little-endian u64 last deployment slot at offset 4 and authority option at 12. A 1 means read the next 32 bytes as a public key. A 0 means no upgrade authority. Reject any other value. Clock must be non-executable, Sysvar-owned and 40 bytes. Its slot at offset 0 must match the response context, with Unix seconds at 32.
3. The 45-byte header is followed by 34,408 bytes with no extra allocation. SHA-256 covers bytes [45, 34453) including any trailing zero bytes. Compare it with the recorded hash. Reject other allocation lengths. Do not hash the metadata, infer an ELF length or normalize the tail. Compare the actual authority and upgrade slot separately. A change invalidates a current match even if executable bytes are unchanged.
4. The web check expires within two minutes of both the finalized clock and the check, rejects future skew beyond 15 seconds and clears old success on retries and read failures. Recheck after upgrades. A malicious site, local clock or RPC can misrepresent evidence. This comparison does not register a [Solana verified build](https://solana.com/docs/programs/verified-builds), sign a PDA, confer audit certification or prove safety.

The best result depends on the web build:

| Web build            | Message when everything matches                                                           |
| -------------------- | ----------------------------------------------------------------------------------------- |
| Ordinary, also in CI | "The executable matches the release record. This app build did not reproduce the source." |
| `build:verify`       | "The devnet program matches our rebuild of the pinned source."                            |

The copyable request asks for a fresh independent review. It names the pinned source and tells the reviewer not to review the previous program instead.
