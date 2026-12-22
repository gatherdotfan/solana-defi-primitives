# Solo Loan deployment evidence

On Loans, open **Verify before you deposit**. This performs a read-only check on demand. No loan list, database, wallet, signature, metadata upload or external verification service is needed to compare the program. The ordinary web build can match a **recorded executable hash only**. The explicit evidence build also compares against a freshly compiled source hash. The two measurements have different times.

## Reproduce the web checks

Use a full Git checkout containing the three revisions below. Review the build inputs before running any code. Use an isolated build host with Rustup's Cargo shim first on PATH, the pinned tools already installed, and a populated, reviewed Cargo registry cache. From `solo-vault-web` run the following. Both browser checks prefixed with LOAN_EVIDENCE_CHECK opt into public **read-only** devnet genesis and finalized account requests. Their other cases, including changed authority, outages, wrong network, stale time and mismatches, use fixtures. Browser clipboard behavior is simulated. Tests open loopback servers on ephemeral ports.

```sh
npm ci --ignore-scripts
npm run build:loan-evidence
LOAN_EVIDENCE_CHECK=rebuilt npm run test:loan-evidence
npm run build
LOAN_EVIDENCE_CHECK=plain npm run test:loan-evidence
npm run check
npm run test:browser
```

Run the rebuild once more to serve the evidence version, then start the normal server with a dedicated loopback PORT and matching APP_ORIGIN. The same assets work with indexed discovery. There is no request-time compilation. The evidence mode builds in a new private temporary directory, deletes it in a finally block and embeds only measured public values in that bundle. No executable, keypair, build log or reusable proof file is an input to the next build. Missing history, compiler, locked dependencies or incompatible tool versions fail the explicit build. Never publish output from a failed build. A successfully compiled different hash is shown as a discrepancy. The ordinary mode explicitly embeds null, even after an evidence build. Existing CI packages the ordinary mode.

## Identity and reproduction inputs

- [Build source](https://github.com/gatherdotfan/solana-defi-primitives/tree/21f7678f0e615e741f19f689af288bbef5ce11ac/solo-loan) at `21f7678f0e615e741f19f689af288bbef5ce11ac`.
- [Deployment record](https://github.com/gatherdotfan/solana-defi-primitives/blob/255a8d7db079ca99eb347ef5e73c9cf77aeabf42/solo-loan/deployments/devnet-v3-2026-12-21.json) names candidate `3deb3e8aca9590dd37f4a39b365066262cdb74ef`. The deployment record, devnet profile and release-hashes file have different purposes. The verified source predates the deployment record.
- Main snapshot `81ec058bde7046fc8849b1b8180632435484998b`. The evidence build requires equal Git object IDs for `solo-loan/program` (whole tree `92aad5eb918fe1e3fc819976bb874253f20f5ce8`), `profiles/devnet.json`, `scripts/profile.sh` and `scripts/verify.sh` relative to Solo Loan at all three revisions. This establishes equality of those repository inputs at those snapshots only. No ancestry or future main claim.
- The program tree contains only Cargo.toml, Cargo.lock, src/lib.rs and src/network.rs. All four blobs are extracted from the source commit with Git replacements disabled. Cargo.lock SHA-256 is `a0c2601f08b6e3da29355fff9fd89da6226fc7d226c8a000ae014663b7b92cee`. It locks dependencies and checksums. The devnet feature selects the compiled network constants. The launchers are inspected as evidence of flags and never sourced by the web build.
- Measured locally on macOS 26.7.3 arm64, Rustup rustc 1.100.0 (0ef1bc386) and Cargo 1.100.0 (3acc79c0c), cargo-build-sbf 4.1.0, platform-tools v1.54 and sBPF rustc 1.89.0. Subprocesses receive only PATH, HOME, `NO_DNA=1`, `LOAN_PROFILE=devnet` and `CARGO_NET_OFFLINE=true`. Tools, registry cache contents and host configuration are external trust inputs. Cargo registry paths can affect emitted bytes. Another host may disagree. Never patch paths, binaries, lockfiles or release pins to force agreement.

For direct independent reproduction, start at the repository root on an isolated host, inspect the pinned manifests, dependency build scripts, toolchain and environment first, then use an empty temporary working directory. Do not execute repository deployment or signing scripts.

```sh
set -eu
rev=21f7678f0e615e741f19f689af288bbef5ce11ac
test "$(git --no-replace-objects rev-parse "$rev:solo-loan/program")" = 92aad5eb918fe1e3fc819976bb874253f20f5ce8
work=$(mktemp -d)
git --no-replace-objects archive "$rev" solo-loan/program | tar -xf - -C "$work"
cd "$work/solo-loan"
shasum -a 256 program/Cargo.lock
rustc -V
cargo -V
cargo build-sbf --version
env -i HOME="$HOME" PATH="$PATH" NO_DNA=1 LOAN_PROFILE=devnet CARGO_NET_OFFLINE=true \
  cargo build-sbf --offline --arch v3 --manifest-path program/Cargo.toml -- --locked --features devnet
wc -c program/target/deploy/solo_loan.so
shasum -a 256 program/target/deploy/solo_loan.so
```

Dispose of the isolated build directory after comparison. Only the executable is needed. The build tool may create temporary deploy output alongside it. Do not open or publish key files.

## Live comparison and review transcript

Check the [Solana loader-v3 layout](https://docs.rs/solana-loader-v3-interface/latest/src/solana_loader_v3_interface/state.rs.html), [upgrade behavior](https://solana.com/docs/core/programs/program-deployment) and [batch account method](https://solana.com/docs/rpc/http/getmultipleaccounts) separately. A reviewer can repeat the following through an independent endpoint.

1. Require getGenesisHash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`. Derive ProgramData under `BPFLoaderUpgradeab1e11111111111111111111111` from the raw 32-byte program key. Fetch [Program](https://explorer.solana.com/address/62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV?cluster=devnet) `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`, [ProgramData](https://explorer.solana.com/address/AQrUP9Yv2LqtvWgHK5qeBL164PWyZXX6FyvMG2AUKD2n?cluster=devnet) `AQrUP9Yv2LqtvWgHK5qeBL164PWyZXX6FyvMG2AUKD2n` and Clock `SysvarC1ock11111111111111111111111111111111` in one finalized base64 getMultipleAccounts call. Use at least slot 535490310 and do not accept regressions.
2. Both loader accounts must belong to loader-v3. Require a 36-byte executable Program with little-endian u32 tag 2 and its 32-byte pointer equal to the PDA. Require non-executable 47,117-byte ProgramData with u32 tag 3, little-endian u64 last deployment slot at offset 4 and authority option at 12. A 1 means read the next 32 bytes as a public key. A 0 means no upgrade authority. Reject any other value. Clock must be non-executable, Sysvar-owned and 40 bytes. Its slot at offset 0 must match the response context, with Unix seconds at 32.
3. For this exact deployment the 45-byte header is followed by 47,072 bytes with no extra allocation. SHA-256 covers bytes [45, 47117) including any trailing zero bytes. Compare the entire slice to the independently built ELF. Reject other allocation lengths. Do not hash the metadata, infer an ELF length or normalize the tail. Compare the actual authority and upgrade slot separately. A change invalidates a current match even if executable bytes are unchanged.
4. The web check expires within two minutes of both the finalized clock and the check, rejects future skew beyond 15 seconds and clears old success on retries and read failures. Recheck after upgrades. A malicious site, compiler, local clock or RPC can misrepresent evidence. This local comparison does not register a [Solana verified build](https://solana.com/docs/programs/verified-builds), sign a PDA, confer audit certification or prove safety.

Local read-only measurements on 2026-12-22 UTC:

| Evidence                                                             | Observation                                                        |
| -------------------------------------------------------------------- | ------------------------------------------------------------------ |
| Direct archived source rebuild and independent finalized loader read | Byte-for-byte equality at slot 535921649, 47,072 bytes             |
| SHA-256, compiled and live                                           | `43ec6d0bc0f48b374eee2ed85937463cbe8f06a173507edc57e00d08809195f5` |
| Last deployment and retained authority                               | 535490310 · `7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq`         |
| Evidence bundle, desktop and mobile                                  | Rebuilt source matched at slots 535923567 and 535923573            |
| Ordinary bundle built immediately afterward                          | Release hash only at slots 535923585 and 535923591                 |

The copyable request asks for a fresh independent review of the SPEC, economics, custody, access checks, rent, fees, recovery, liveness, finite tests and scoped Lean claims. The Lean transition and evaluator proofs rely on environment assumptions. No proof connects all Rust, compiled instructions or runtime effects to that model. See [CORRESPONDENCE.md](https://github.com/gatherdotfan/solana-defi-primitives/blob/21f7678f0e615e741f19f689af288bbef5ce11ac/solo-loan/CORRESPONDENCE.md).
