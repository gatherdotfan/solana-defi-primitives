# Real local-validator test

Run from the repository root:

```sh
SQUADS_V4_ELF=/absolute/path/to/pinned/squads_multisig_program.so \
  vault-v1/scripts/verify.sh local
```

Requires the pinned external Lean SDK check, Cargo with the locked dependencies
cached, `curl`, and `solana-test-validator`. The checked validator version is
4.1.2. `cargo fetch --manifest-path vault-v1/local-validator/Cargo.toml --locked`
populates a missing dependency cache. `VAULT_V1_ELF` selects the exact Vault ELF;
its hash is recorded. The Squads ELF must match the pinned local build hash.

The runner creates a new ledger, starts a loopback-only validator, and stops its
own validator on completion or test failure. It does not read user wallets or
send transactions to devnet/mainnet. Test keys exist only in process memory;
genesis JSON contains public account state. The default RPC port is 18899,
with adjacent websocket/faucet/gossip ports and dynamic ports 19000-19100.
`VAULT_LOCAL_PORT` overrides the RPC/adjacent ports. A conflicting port fails.

Programs are installed at genesis with upgrade authority retained, and their
ProgramData bytes and authority are read back at the end. This is **not** a test
of CLI deployment, upgrade, or finalization. Squads' global ProgramConfig is a
genesis fixture because its initializer is restricted to the Squads production
key. Multisigs, configuration proposals, Vault state, spending proposals and
transaction accounts are created through actual signed transactions.

The scenario confirms 30 transactions, including six intended rejections:

- Create an eligible existing Squads wallet and execute prior policy activity.
- Prefund and create Vault with all three signatures and exact stored bytes.
- Reject a wrong destination, unsigned withdrawal, overdraw and reinitialization.
- Roll back a successful withdrawal when a later instruction fails.
- Withdraw partially and fully, deposit again, and withdraw using all three
  original keys, including a zero withdrawal.
- Spend from the fixed custody PDA through Squads with two actual approvals.
- Call Vault through a real Squads CPI with an original transaction signer;
  roll back that CPI and Squads proposal state after an enclosing failure,
  then retry the same approved proposal successfully.

Rejection checks require the exact expected error and instruction index, actual
Vault invocation logs, and unchanged tracked accounts. The fee payer is separate
and still pays transaction fees. Negative cases are submitted to the validator;
simulation rejection alone does not count as a runtime rejection.

Each run retains `run.log`, `report.json`, validator metadata, genesis fixtures,
transaction signatures/simulations/confirmed metadata, final account snapshots,
and deployed-byte/authority checks under `../build/local-validator/`. Reports
pin the harness, locks, validator executable and both program artifacts and
reject input changes during execution. Failed runs are retained too.

This is finite real-runtime evidence. It does not prove arbitrary nested caller
traces, the source-to-ELF refinement premises, deployed Squads equivalence, or
production release safety. The Rust scenario starts from the existing LiteSVM
integration flow and adds RPC rejection, deposit, and nested-CPI checks; neither
suite substitutes for the other.
