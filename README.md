# DeFi Primitives

Small, open source programs for finance on Solana. Each one does one thing, and anyone can
check what it does and which code runs on the network.

The first is **Solo Loan**: a loan between two people, secured by collateral. Borrow or lend
USDC with SOL as collateral, or SOL with USDC as collateral. More programs will be added when
they are finished.

> [!WARNING]
> **Devnet only. Use test assets.** Devnet is the public test network of Solana,
> where coins have no value. Solo Loan is not on mainnet, the real network. The program on
> devnet is a test version that can still be changed. It has had no independent outside audit.
> You use it at your own risk, so check it yourself first. This page shows how.

- [How a loan works](#how-a-loan-works)
- [Why it is small](#why-it-is-small)
- [Check it yourself](#check-it-yourself)
- [Run the website](#run-the-website)
- [What is in this repository](#what-is-in-this-repository)

## How a loan works

```text
Offer open ----accept----> Loan running ----repay----> Repaid
    |                           |
    |                           +-----claim (from the deadline on)----> Defaulted
    +------cancel----> Cancelled
```

1. **Offer.** A borrower or a lender sets the amounts and the time to repay, and locks their
   side in the program at once.
2. **Accept.** The first person to accept gets the offer. The borrower receives the loan, the
   collateral stays locked, and the time starts.
3. **Repay or claim.** Anyone can repay, once and in full. If nobody has repaid by the deadline,
   the lender can claim the collateral. A late repayment still works until the lender claims.
4. **Withdraw.** Each side withdraws what it is owed. The program sends it only to that person.

**Example.** A lender offers 1,000 USDC for 30 days, for 10 SOL as collateral and 1,050 USDC
back. The lender locks 1,010 USDC: the loan and a fee of 1%. The lender always pays the fee, when
the loan starts. It goes to one fixed address, the treasury.

| What happens       | The borrower ends with                            | The lender ends with                  |
| ------------------ | ------------------------------------------------- | ------------------------------------- |
| The loan is repaid | the 10 SOL back, after paying 50 USDC of interest | 1,050 USDC                            |
| It is not repaid   | the 1,000 USDC                                    | the 10 SOL                            |
| Nobody accepts     | (there is no borrower)                            | their 1,010 USDC back, after a cancel |

Network fees and storage deposits come on top.

## Why it is small

Less code means less that can go wrong. The program is about 800 lines of Rust. There is no price
oracle, no liquidation, no partial repayment, no extension and no expiry of offers. There are no
admin functions: the code gives nobody the power to pause a loan, change its terms or move
its funds outside these rules.

One such power exists outside the code today: whoever holds the upgrade key can replace the
program on devnet. On mainnet the program will be made immutable, so that nobody can.

The risks that remain are written down. The most important ones:

- If prices move, the collateral can become worth less than the loan. No rule protects you.
- An offer stays open until somebody accepts it or its maker cancels it, also if prices move.
- The issuer of USDC can freeze accounts. A frozen account can block a USDC payment.
- SOL or USDC sent directly to a loan address does not repay a loan.

All rules are in the [design](solo-loan/DESIGN-V2.md), with the complete list of
[accepted risks](solo-loan/DESIGN-V2.md#accepted-risks).

## Check it yourself

You do not have to trust us. These checks need no wallet and no funds, and each stands on its own.

| Question                                           | Check                                                 | You need                                            |
| -------------------------------------------------- | ----------------------------------------------------- | --------------------------------------------------- |
| What does the code do?                             | [Read it](#1-read-the-code)                           | A browser                                           |
| Is this the code that runs on devnet?              | [Rebuild and compare](#2-compare-it-with-devnet)      | Rust, Solana tools                                  |
| Are the rules safe, in every order of calls?       | [Proof of the rules](#3-check-the-proof-of-the-rules) | Lean, or only a browser                             |
| Does the Rust code follow the rules?               | [Proof of the code](#4-check-the-proof-of-the-code)   | Rust, Lean, a Mac with Apple Silicon, 10 GB of disk |
| Does the built program behave, also when attacked? | [Tests](#5-run-the-tests)                             | Rust, Solana tools, Python 3                        |

We ran all of them on a Mac with Apple Silicon. Checks 2, 3 and 5 are not tied to one system, but we
have not tried them on Linux yet. On our Mac, the proofs took about
3 minutes (check 3) and 4 minutes (check 4), and the tests about 8 minutes, plus the time to download
and install the tools.

Start with a copy of the repository:

```sh
git clone https://github.com/gatherdotfan/solana-defi-primitives.git
cd solana-defi-primitives
```

Tools, for the checks that need them:

- [Rust](https://rustup.rs), used here: 1.100.0
- [Solana tools](https://docs.anza.xyz/cli/install), used here: 4.1.2. In the install command on
  that page, write `v4.1.2` in the place of the version
- [Lean](https://lean-lang.org/install/manual/): install `elan`, which then gets the right version,
  4.36.0
- Python 3, and for the website [Node.js](https://nodejs.org) 24

### 1. Read the code

The whole program is three files. Read them in this order:

1. [`actions.rs`](solo-loan/program/src/actions.rs): the seven actions, from offer to refund
2. [`logic.rs`](solo-loan/program/src/logic.rs): the checks, the fee and how a loan is stored
3. [`lib.rs`](solo-loan/program/src/lib.rs): the thin layer that connects them to Solana

### 2. Compare it with devnet

Build the program and download the one on devnet:

```sh
cd solo-loan/program
cargo build-sbf --arch v3 --tools-version v1.56 -- --features devnet --locked
solana program dump -u devnet 8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K devnet.so
shasum -a 256 target/deploy/solo_loan.so devnet.so
cd ../..
```

Both lines must show the same hash, today this one:

```text
e0f6c563c113b039924fe257800e1f214e2d81fa09c65e9ba413c16005fc7a9a
```

Equal hashes show that this source is what runs on devnet. They do not show that it is safe.
If yours differ, first compare your tool versions with the ones above. More: [DEVNET.md](solo-loan/deployments/DEVNET.md).

### 3. Check the proof of the rules

The rules of a loan are written as a small model in Lean, a language in which a computer checks
mathematical proofs. The theorems say, among other things, that only the right people get the
funds and that no funds are ever locked, in every order of calls. The second one has a condition: the USDC
accounts of both people work, and the issuer of USDC has not frozen the account of the loan.

```sh
solo-loan/proof/spec/check.sh
```

The last line must be `specification: ok`. Read
[`Model.lean`](solo-loan/proof/spec/Model.lean) for the rules and
[`Theorems.lean`](solo-loan/proof/spec/Theorems.lean) for what is proved.

Without installing anything, you can see the two main theorems on the public Lean proof directory,
which checked them with its own computers:

- [Only the right people get the funds](https://proofs.leanclient.app/devnet/proofs/f2a6c7f0bed3efff1165623642fd7068ddee155ba8d635181762891c3d5be277)
- [No funds are ever locked](https://proofs.leanclient.app/devnet/proofs/2e1e02726b4c4997ff0f74111cb405c77360d7806ec7d67d1bd5ec1bac706b1f)

This check is about the rules only, not about the Rust code. That is the next one.

### 4. Check the proof of the code

`actions.rs` and `logic.rs` are translated to Lean by a tool, and it is proved that they follow the
rules above. Install Rust and Lean first. The setup then downloads the translation tools into the folder
`solo-loan/artifacts/refine`. If it stops halfway, delete that folder and start it again.
The first command makes this version of Lean your default one.

```sh
elan default leanprover/lean4:v4.36.0
cd solo-loan
proof/setup.sh
proof/code/check.sh program
cd ..
```

The last line must be `code: ok`. The [proof page](solo-loan/proof/code/README.md) says in plain
words what is proved, what is assumed and what is not covered.

### 5. Run the tests

The tests run the built program in a simulated network: whole loans, wrong accounts, attacks,
races and random calls.

```sh
cd solo-loan
python3 scripts/token-fixtures.py
tests/run-all.sh
cd ..
```

The last line must be `ALL PASS`. More tests, also with a real validator and a Squads multisig, are in
[VERIFICATION.md](solo-loan/VERIFICATION.md).

### What these checks cannot show

- The proofs are about the rules and the Rust source, not about the compiled file. That file is
  tested, not proved.
- `lib.rs`, Solana itself and its token programs are assumed to work as described.
- Prices, wallets, the issuer of USDC and the website are outside the proofs.

[VERIFICATION.md](solo-loan/VERIFICATION.md) has the complete list. If you find a problem, please
[report it privately](SECURITY.md).

## Run the website

The website is not hosted yet, but you can run it on your computer:

```sh
cd web-app
npm ci --ignore-scripts
npm run build
npm start
```

Open <http://127.0.0.1:4175>. You can browse the loans on devnet, and the **Verify** page compares the
program there with the recorded hash. To sign with a wallet you need your own free devnet
connection: see [web-app/README.md](web-app/README.md#run-locally).

## What is in this repository

| Folder or file                                  | What it is                                              |
| ----------------------------------------------- | ------------------------------------------------------- |
| [solo-loan](solo-loan/README.md)                | The program, its design, proofs, tests and guide        |
| [solo-loan/docs](solo-loan/docs/INTEGRATION.md) | Developer guide: use loans from your own app or program |
| [web-app](web-app/README.md)                    | The website and its small server                        |
| [SECURITY.md](SECURITY.md)                      | How to report a security problem                        |
| [CONTRIBUTING.md](CONTRIBUTING.md)              | How to report a mistake or suggest a change             |

The code is under the [MIT license](LICENSE), with [third-party notices](THIRD_PARTY_NOTICES.md). The
website also has Terms of Service, on its page `/terms`. It asks you to accept them before your first loan.
