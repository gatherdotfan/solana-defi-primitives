# Solo Vault withdrawal arithmetic

`Proof.lean` checks the Aeneas translation of `program/src/lib.rs::balances`
at `3387425377d01fc5f63f61684c035c0d4397cf16` against the withdrawal
arithmetic in `SPEC.md`. The two roots have no input preconditions.

* `VaultRefinement.balances_all` covers every vault balance, recipient
  balance, amount and reserve in u64. In order, zero amount gives
  `ZeroAmount`, insufficient vault funds give `InsufficientFunds`, a zero
  remainder or one below reserve gives `Reserve`, and recipient overflow
  gives `Overflow`. Otherwise the result contains the exact difference and
  sum, the vault stays positive and at least at reserve, and the total
  in mathematical naturals is conserved.
* `VaultRefinement.balances_total` gives outer Aeneas success on every
  input, excluding modeled panic and divergence. Application errors are
  inner typed Rust `Error` values.

## Reproduce

Use a fresh physical export of the revision containing these files, on
Apple Silicon macOS with Xcode command line tools, rustup, Python 3.10+
and Lean 4.36.0. Allow roughly 15 GiB and network access during setup.
Use the official Lean darwin_aarch64 tar.zst (SHA-256
`49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd`).
Put its extracted bin directory first on PATH, ahead of any elan shims.
Run from solo-vault with a clean environment and no ancestor Cargo config.

```sh
bash refinement/setup.sh
python3 refinement/verify.py
```

Setup runs once per export. It installs private dependencies in
`artifacts/refine`. Verification works offline. Discard the export after use.
Tool pins follow the original Solo Loan arithmetic pipeline at
`f8f521689e816de1b62b4c81eac3d7bdcbea86d9`. See setup.sh for the dated
Charon and Aeneas releases and pins.sha256 for exact inputs.

The gate writes fresh physical copies of lib.rs and Cargo.lock. It removes
`"cdylib", ` and the `[dev-dependencies]` heading from the temporary manifest:
rlib only, with the existing solana-address 2.8.0 curve25519 and sha2
features enabled for host typechecking of unrelated PDA code. It selects
no-entrypoint to omit entrypoint, allocator and panic macros. Host dev
profile uses debug assertions, overflow checks and unwind on
aarch64-apple-darwin. The selected function and Error have no cfg branches,
address operations or entrypoint dependencies. No release profile is built.

The gate checks pins, host cfg and compiled backend module hashes, regenerates
Extracted.lean with Charon and Aeneas, compares bytes and compiles the fresh
result. It checks the printed universal statements and transitive axiom
lists against a fixed digest. Only propext, Classical.choice and Quot.sound
are allowed. Two further Rust copies change the reserve comparison and move
recipient addition before the reserve guard. Each must translate, prove its
changed outcome in Controls.lean and fail the original universal proof.
At (2,0,1,1) the boundary mutant rejects a valid withdrawal. At
(1,u64::MAX,1,0) the reordered mutant reports Overflow instead of Reserve.

The proof relies on the host Rust frontend, Charon, Aeneas and its standard
library semantics, trusted tool distributions and the Lean kernel.
It does not establish ProgramError conversion, caller checks, live rent,
account writes, other program paths, runtime behavior or LLVM/sBPF
equivalence. Pins detect drift against a reviewed checkout. They cannot
authenticate an untrusted checkout or host.
