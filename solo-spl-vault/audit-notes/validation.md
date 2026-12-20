# Account-validation review

Pinned c606994. Source reviewed independently: program/src/lib.rs, state encode/decode,
creation and withdrawal validation, seed construction, TransferChecked wire format.
No actionable production defect identified in this lane. Execution pending root run.

New audit_validation.rs contains six tests covering all custody COption tag/high-byte
and delegated-amount boundary checks; inactive COption payload acceptance through an
actual transfer; recipient overflow/source-underflow error precedence; rent/empty-System
candidate validation; malformed state lengths/disabled-backup final byte; and instruction,
count, alias, signature precedence. Most cases explicitly inject malformed account state;
they establish defensive behavior, not reachability through the public instructions.

Source observations:
- Lines 192–211 reject wrong runtime owner, executable token accounts, bad exact layout,
  mint, frozen/uninitialized/native state and custody delegate/close permissions.
- Lines 224–237 establish decode/count/distinctness ordering; 247–283 establish creation
  privileges, external account checks, canonical derivation and current rent checks.
- Lines 346–373 bind state ownership, configured addresses, enabled signer, canonical
  PDA/bump and checked arithmetic before token CPI. No state write occurs in withdrawal.
- Lines 374–401 use stored seeds and decimals for tag-12 TransferChecked, with signer
  permission only on the vault PDA and writable permission only on custody/destination.
- Recipient ownership separation is deliberately creation-only, as documented; this
  protects the destination address, not an immutable recipient-owner identity.
- An operational authority might already be a recipient delegate or later acquire recipient
  ownership. That does not violate address confinement and is an explicit recipient-side
  external-control risk, not an authorization bypass of this program.
