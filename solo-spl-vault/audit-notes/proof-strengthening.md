# Proof strengthening after audit

Modified only `spec-lean/SoloSplVault.lean` in this lane. Built successfully using
Lean 4.36.0 via the absolute Lake executable supplied by root. All 16 theorem
reports contain only standard foundational dependencies; no placeholders/custom
axioms. Root owns verifier integration and the final full gate.

New theorems:
- `step_wellFormed`, `trace_wellFormed`: all three balances remain within u64
  if the initial balances are within u64. Withdrawals use checked recipient bound
  and subtraction; deposits use checked vault bound and donor subtraction.
- `trace_conservation`: three-account conservation through entire traces.
- `withdrawal_ledger_correspondence`: assuming the input ledger agrees with input
  state at custody and recipient, the defined full-ledger withdrawal agrees with
  output state at both addresses and leaves every other address unchanged.
- `configBytes_length`: explicit configuration serialization has 180 bytes.
- `step_bytes_immutable`, `trace_bytes_immutable`: initialized state serialization
  remains equal across steps/traces.
- `creation_authorization`: creation requires primary identity/signature and the
  enabled backup identity/signature. These are explicit fields of CreateAllowed,
  rather than hidden inside opaque creationValid. Address binding and basic
  separation are also explicit creation premises.

Existing eight named theorems remain present. `creationValid` remains an opaque
predicate for lower-level runtime validation; no claim that Lean validates System
allocation, rent or serialized account inputs. Signatures are authenticated
context inputs; the proofs do not establish runtime authentication.

Keys are Fin(2^256) and encode as 32 little-endian bytes. Rust keys are raw arrays;
this interpretation is specified in the model but no Rust-array/model bridge,
encoder/decoder refinement, or compilation proof is supplied. `stateBytes` is an
explicit model serialization, not direct runtime byte observation. Its immutability
follows from fixed configuration, while the independent compiled runtime tests
still supply the actual byte-equality evidence. No roundtrip/injectivity theorem
is claimed. The meaningful new bridge is ledger/state agreement; it still assumes
classic Token implements the declared transfer semantics.
