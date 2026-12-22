# Independent internal artifact review

Date: 2026-12-20. Result: **PASS for source/build/deployed-byte provenance**.
This is an independent internal-agent review, not external certification or a
new contract security audit.

## Evidence

- Source exported directly with git archive from commit
  `9299cc95cd223e704ccef2ae659a026c1c435930`, only `solo-vault/program`.
- Clean isolated build: installed cargo-build-sbf 4.5.0, `--arch v3
  --tools-version v1.57 -- --locked`. Build succeeded. Existing dual cdylib/rlib
  LTO limitation was emitted by the builder and remains applicable.
- Reproduced ELF: 16560 bytes; SHA-256 `ee60d39017b8d6b0b5a163a01a587a0524a4e5948806e63b05925db8fd20963d`.
- Public devnet RPC genesis verified: `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`.
- Finalized RPC context slot: 535231863.
- Program: `GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw`, executable, upgradeable-loader owned.
- Decoded program account points to ProgramData `FzNTFj9YyFDbJd9NGBCbrcTJi77sx5wFV83kacFqPytx`.
- Decoded ProgramData deployment slot: 535218251.
- Upgrade authority remains **Some(7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq)**, not revoked.
- Deployed payload: 19984 bytes; SHA-256 `799dffc964071ab1290f48f0bf26392fe06ec7f4c46ece1ef75c74787578e5bc`.
- The entire compiled ELF matches the deployed prefix byte-for-byte; every
  remaining deployed padding byte is zero. Both hashes match the deployment
  record. Account data was decoded directly from read-only JSON RPC responses.

## Boundaries

No transactions, deployments, authority changes, key reads, branch changes or
contract changes were performed. No `vault-v1/` or `solo-spl-vault/` source was
read or built. Runtime tests and Lean proofs were not rerun in this narrow
provenance check. This verifies compilation reproducibility and RPC-reported
ledger bytes, not compiler correctness, exhaustive contract behavior, or future
immutability. RPC honesty/TLS and the local toolchain remain assumptions.

All isolated build artifacts and temporary files from this check were removed.
Only this report is retained. The source remains on the existing branch; this
review made no commits or pushes.
