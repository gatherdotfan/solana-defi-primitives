# What was proved and tested

Two questions matter most. Can money ever be locked in a loan? Can anybody except the right person get money?
The proofs and the tests below look for an answer in different ways. None of them replaces an independent
outside audit, and there has been none. Check the program yourself before you use it.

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
python3 scripts/token-fixtures.py                 # Token programs that the tests load, checked by hash
(cd tests/squads && npm ci --ignore-scripts && node fetch-fixtures.mjs)   # only for Squads, from public devnet
(cd tests/guide && for d in . client client-new client-nostd hand; do (cd $d && cargo fetch --locked); done)
```

Then `tests/run-all.sh` comes first, because it also builds what the later commands need. `plant.py` without a name
plants every mistake, which takes many hours.

## Prepare the proofs

`proof/spec/check.sh` needs only Lean 4.36.0, installed with elan. The proof about the Rust source needs Charon and
Aeneas too. `proof/setup.sh` installs the pinned versions below `artifacts/refine`, on a Mac with Apple Silicon. The
last line of each check must end with `ok`.
