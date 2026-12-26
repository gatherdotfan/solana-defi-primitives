# The proof about the program itself

Solo Loan is a small Solana program: a loan between two people, of USDC with SOL as collateral or of SOL with USDC as collateral. This folder proves, in Lean 4, that its real Rust code does what
[DESIGN-V2.md](../../DESIGN-V2.md) says, for all eight calls: create, accept, repay, cancel, claim, pay out SOL, pay out USDC, refund.

The Rust files `logic.rs` and `actions.rs` are translated to Lean by the tools Charon and Aeneas, unchanged (`extract.sh`, result in `Core/`). `lib.rs`, the thin layer
between them and Solana, is not translated; what it does is written down in `Solana.lean`, with sources.

## What to read

Four files are enough to know what is proved. The other files are proofs, which Lean checks.

1. `../spec/Model.lean`: the rules of a loan on one page of code, and `story`, the table of who gets what.
2. `Solana.lean`: everything that is assumed.
3. `History.lean`: what can happen on the network, and what is counted.
4. `Main.lean`: the answers. 16 theorems, one plain sentence each.

## What is proved

**Everything that can happen.** A `History` starts on the day of the deployment. In it are any successful calls of the program, by anybody, with any data, accounts and signers, on any
loans, and between them anything that other people and programs can do: send SOL or USDC, freeze and unfreeze accounts, close or give away their own, let time pass, change the rent.
In every history each loan lives exactly by the rules of `Model.lean`, on the real balances (`history_life`).

**Only the relevant parties get the funds** (`Main.lean` 1 to 7).

* In every call only the signer pays, exactly the price of his action, and only the borrower, the lender and, for the fee, the treasury receive, exactly the listed amounts.
* Nobody's USDC leaves an account without the signature of its holder or of his delegate, who is held to his limit.
* Over the whole life of a loan everybody gains and loses exactly what the design says, in all three endings. On top of it only: stray USDC goes to the receiver of the USDC; stray SOL and
  the deposit of the loan's USDC account go to the maker.
* The terms never change. The second party signed exactly these terms. Accounts that `create` did not make never pass.
* No call touches another loan.

**No funds are ever locked** (`Main.lean` 8 to 16).

* The loan always holds what it owes.
* The maker can always cancel an open offer. The lender can always claim from the deadline on. Anybody can repay until then, and also later until the claim.
* After the end each of the two sides can be paid by anybody, without a signature, and nobody can stop the SOL side.
* From every moment there is a way out in at most four calls. The conditions are listed in theorem 15: the parties' own USDC accounts work, Circle has not frozen the
  loan's account, the deadline of an active loan is there, and the rent rule of the network is met.

**The assumptions are not empty.** `Network.lean` builds a small network on which all of them are true at once. On it `Lives.lean` runs the translated Rust through twelve whole lives, offers
of borrowers and of lenders, SOL or USDC lent, repaid, defaulted and cancelled, and shows the exact gain of everybody at the end (`every_life`). `Examples.lean` runs each action once.

## What is assumed

* **`lib.rs` and Solana do what `Solana.lean` says**: the 20 methods, the System program, the Token program, the program for associated token accounts (ATA). This was read in the source code, line by line; it is
  not proved. The clauses about the System, Token and ATA programs were also compared with the real programs on random cases, in both directions (`assumptions.rs`); one of the three Token programs there has the hash
  of the one on mainnet and devnet (2026-12-23).
* **A call that ends with an error or a panic changes nothing**, and neither does a transaction that fails later. This is a rule of the network. So only successful calls are in a history.
* **Addresses do not collide.** No loan address is also the address of something else, for all people who ever sign a call and the treasury (`known` in `Solana.lean`). Somebody would have to find a collision of
  SHA-256, about 2^128 tries. Theorems about a person's USDC also ask that no other party has the same USDC account address (`OwnAccount`), for the same reason.
* **Rules of the network between calls** (`Others` in `History.lean`): only this program changes the data of its accounts or takes lamports from them; an account is deleted only
  when it has no lamports, and a loan always has some (proved); a new account of this program is full of zeros; the clock never goes back; the rent is never 0; nobody else can sign for a loan address, so nobody else takes USDC out of the loan's account or closes it. USDC has no feature by which Circle could take tokens out of an account;
  it can only freeze.
* **The program starts fresh**: at the first moment no loan address is in use. True for a new program address. Not true for one where another version made loans before.
* **The program never changes.** True once it is immutable.
* **All SOL together, and all USDC together, stay below 2^64 of their smallest units** (`Fits` in `Solana.lean`). All SOL is about 6 * 10^17 lamports, and the Token program keeps the supply of a coin in 64 bits.
* **The treasury** is an ordinary wallet or the vault of another program: not a loan and not the USDC account of one. The address for mainnet is not chosen yet.

## What is not covered

* The compiler. The proof is about the Rust source, not about the bytes that run on the network. The release build must keep `overflow-checks = true`, which `check.sh` tests.
* The tools Charon and Aeneas, and Lean itself with its three standard axioms.
* The theorems that a call works assume that it is made properly (`Live`): the right accounts marked writable, both programs in the list, enough compute units, at most three programs above this one, and the network
  feature `create_account_allow_prefund` on (only `create` needs it). If another program makes the call, nobody who receives SOL may be an executable account; sent directly, that works too. A payer of USDC
  is an ordinary wallet; for a multisig account of the Token program it is not proved that his call works.
* If the USDC account of a party is frozen, closed or given away, or Circle freezes the loan's account, that USDC waits there until it works again. The program cannot change this. The SOL side is not affected.
* If the rent of the network rises during a loan, the loan account can lack the difference for a SOL payout. Anybody can send it.
* If the maker pays from the USDC account of somebody who allowed it (a delegate), the USDC theorems for persons (`OwnMoney`) do not speak about that loan. Theorems 1 and 3 do.
* Prices, the choice of the terms, the app, and whether a person signs what he wants to sign.

## How to run it

On a Mac with Apple Silicon, from the folder `solo-loan`. The first two lines are needed only once; they install the tools into `artifacts/refine` (about 10 GB).

```sh
elan default leanprover/lean4:v4.36.0
proof/setup.sh
proof/code/check.sh program
```

`program` is the folder with `Cargo.toml` and `src/`. `OUT=/some/empty/folder proof/code/check.sh program` puts the compiled files elsewhere. If the setup stops halfway, delete `artifacts/refine` and start it again.

It refuses to run if `logic.rs`, `actions.rs` or `lib.rs` is not exactly the source that was translated and read. It compiles everything from nothing, a few seconds a file; refuses `sorry`, new axioms and files
that are not in its list; and prints the axioms of each main theorem. The last line must be `code: ok`. The theorems about the rules alone are checked by `../spec/check.sh`.

`assumptions.rs` is a test, not a proof: it needs a copy of `tests` (its first lines say how to run it).

`mutate.py PROGRAM_FOLDER` measures whether the proofs notice mistakes. It plants 242 mistakes, one at a time, in copies of `logic.rs` and `actions.rs` (`--list` shows them), translates each, and
says which theorem fails first. It takes one to two hours (use `--out FOLDER` to keep the logs), and the last line must be `mutate: ok`. Some changes in its list are harmless on purpose (`same`): most of them break a proof too, because a proof
follows the text of the program. So a failing proof alone does not mean that there is a bug. `lib.rs` is not in it: there every change is refused by its hash.

If the Rust changes: read `lib.rs` against `Solana.lean`, run `extract.sh PROGRAM_FOLDER`, then `check.sh`. How the proofs are made is in [Statements.md](Statements.md).
