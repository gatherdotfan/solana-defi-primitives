# What was proved and tested

Two questions matter most. Can funds ever be locked in a loan? Can anybody except the right person get them?
The proofs and the tests below look for an answer in different ways. None of them replaces an independent
outside audit, and there has been none. Check the program yourself before you use it.

The [front page](../README.md#check-it-yourself) shows the shortest way. This page lists every check.

| Check | What it covers | How to run it (from `solo-loan`) |
| --- | --- | --- |
| Rules, in Lean | The rules of the [design](DESIGN-V2.md), in every order of calls | `proof/spec/check.sh` |
| Rust source, in Lean | `logic.rs` and `actions.rs`, translated to Lean, follow these rules | `proof/code/check.sh program` |
| Mistakes against the proofs | 242 planted mistakes in the Rust source | `python3 -B proof/code/mutate.py program` |
| Compiled program | Ten test files on the Token program of mainnet and devnet, eight of them also on two others | `tests/run-all.sh` |
| Developer guide | Every code sample of the guide, unchanged | `tests/guide/run.sh` |
| Real validator | Whole loans on a validator on your computer | `tests/run-validator.sh loan` |
| Squads | The same with a Squads multisig | `tests/run-validator.sh squads` |
| Mistakes against the tests | Planted mistakes in the program, built and tested one by one | `python3 -B tests/plant.py NAME` |
| Model | Every order of calls in a small model | `cd design-model && python3 run.py` |

The two main theorems about the rules are also on the public Lean proof directory, which checked them itself:
[only the right people get the funds](https://proofs.leanclient.app/devnet/proofs/f2a6c7f0bed3efff1165623642fd7068ddee155ba8d635181762891c3d5be277) and
[no funds are ever locked](https://proofs.leanclient.app/devnet/proofs/2e1e02726b4c4997ff0f74111cb405c77360d7806ec7d67d1bd5ec1bac706b1f).
They are about the rules only, not about the Rust source or the compiled file. The second one has a condition: the USDC
accounts of both people work, and the issuer of USDC has not frozen the account of the loan.

## Limits

- The proof is about the Rust source, not about the compiled file. The compiled file is tested, not proved.
- `lib.rs`, the thin layer to Solana, is not translated. What it does, and what Solana and its System, Token and
  associated token programs do, is written down as an assumption. [proof/code/README.md](proof/code/README.md) lists all
  assumptions and everything that is not covered.
- The tests are finite, also the random ones.
- The mainnet build does not compile yet, on purpose: its treasury is not chosen.
- Prices, freezes by the issuer of USDC, wallets and the web app are outside the program.

## Prepare the tests

Used here: rustc 1.100.0, cargo-build-sbf 4.1.0 with platform-tools v1.56, solana-test-validator 4.1.2, Python 3 and
Node.js 24. From the folder `solo-loan`, once:

```sh
python3 scripts/token-fixtures.py
(cd tests/squads && npm ci --ignore-scripts && node fetch-fixtures.mjs)
(cd tests/guide && for d in . client client-new client-nostd hand; do (cd $d && cargo fetch --locked); done)
```

The first line gets the Token programs that the tests load and checks their hashes. The second is only for the Squads
test and reads from public devnet. The third is only for the samples of the developer guide.

Then `tests/run-all.sh` comes first, because it also builds what the later commands need. `plant.py` without a name
plants every mistake, which takes many hours.

## Prepare the proofs

`proof/spec/check.sh` needs only elan, the installer of Lean; it fetches Lean 4.36.0 by itself. The proof about the
Rust source needs Charon and Aeneas too. First make Lean 4.36.0 the default with `elan default leanprover/lean4:v4.36.0`.
Then `proof/setup.sh` installs the pinned versions below `artifacts/refine`, on a Mac with Apple Silicon. That takes
about 10 GB of disk space. The last line of each check must end with `ok`.
