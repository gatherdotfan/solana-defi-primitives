# Vault V1 instruction specification

The authoritative product design is `../docs/DeFi_Infrastructure_Whitepaper.pdf`,
including its Primitive 1 implementation profile. This file records the byte ABI.

## Identity and authorization

One canonical PDA per fixed Squads custody address and program deployment:
`find_program_address([b"vault-v1", custody_pubkey], vault_program_id)`.
There is no nonce. Three distinct regular keys sign top-level creation. Any one
original key may later withdraw. The owner custody address receives withdrawals;
it does not replace the original three withdrawal keys.

The authentic Squads V4 program is
`SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`. Its current multisig account must
have exactly three matching distinct members, threshold two, zero external
configuration authority, and Vote permission for every member. Each pair's
permission union must be `7` (Initiate, Vote, Execute). Both optional rent-collector
layouts are accepted. Existing multisigs are supported; historical spending
limits/approvals and subsequent recipient spending are outside Vault guarantees.

## Create

Data: `[0, custody_index_u8]`, exactly two bytes. Exactly eight accounts:

| Index | Account | Required privilege |
|---|---|---|
| 0 | Canonical Vault PDA, prefunded, System-owned, empty data | writable |
| 1 | Canonical Squads custody PDA for the given index | read-only sufficient |
| 2 | Squads multisig configuration PDA | read-only sufficient |
| 3 | Original key A, in Squads stored order | transaction signer |
| 4 | Original key B, in Squads stored order | transaction signer |
| 5 | Original key C, in Squads stored order | transaction signer |
| 6 | Executable System Program | read-only |
| 7 | Authentic Instructions sysvar | read-only |

Duplicate account encodings are rejected. The current top-level instruction
must invoke this Vault program with these eight accounts, and its three signer
entries must match keys A/B/C. Creation through CPI is unsupported. No freshly
created Squads account is required.

Fund the Vault address through a normal native System transfer, before creation
or earlier in the same transaction. Funding must cover the retained reserve.
Prefunding grants no rights and does not prevent later legitimate creation.
The handler invokes only System Allocate(144) and Assign(this program), signed
with the canonical Vault seeds. The version marker is written last.

## Withdraw

Data: `[1, amount_u64_le]`, exactly nine bytes. Exactly three accounts:

| Index | Account | Required privilege |
|---|---|---|
| 0 | One original registered key | signer |
| 1 | Initialized Vault | writable |
| 2 | Permanently fixed Squads custody recipient | writable |

The handler validates program ownership, non-executable status, exact 144-byte
size, version marker, distinct Vault/recipient keys, stored recipient equality,
and registered signer membership. It subtracts exactly the encoded amount and
credits exactly that amount to the recipient. Underflow, recipient overflow,
or insufficient retained reserve rejects before any balance write. Zero amounts
are allowed. There is no withdrawal CPI, fee, close, recovery, or configuration
instruction. Native deposits remain permissionless.

## Account layout

| Offset | Bytes | Field |
|---|---|---|
| 0 | 8 | `VAULTV1\0` marker |
| 8 | 32 | key A |
| 40 | 32 | key B |
| 72 | 32 | key C |
| 104 | 32 | fixed custody recipient |
| 136 | 1 | canonical Vault bump |
| 137 | 7 | zero padding |

The 144-byte state is immutable after creation. Actual account lamports are the
balance; no parallel accounting counter exists.

Public execution uses one 448-byte transient workspace, with disjoint regions
for Rent `[0,24)`, Squads validation `[24,184)`, and initialization `[184,448)`.
It is separate from persistent account data. All fallible protocol code is
inlined; remaining outlined helpers are infallible. This permits certification
without private argument/result slots in the compiler's calling convention.

## Retained reserve and liveness

The authentic Rent syscall supplies the current rate and threshold. The adapter
matches native integer rent calculations for threshold 1.0 or 2.0 and the upstream
rate bounds, for 144 bytes plus 128 bytes of account overhead. It retains
`max(raw_current_rent_minimum, 1 lamport)` so a zero-rent policy cannot close it.
A full withdrawal specifies the current balance minus that retained reserve.
Later deposits remain; they do not increase an already signed amount.

Unsupported future rent policies fail closed and may permanently block exits
from an immutable deployment. A new deployment cannot unlock the old account.
Availability also depends on sufficient funds, destination arithmetic capacity,
transaction inclusion, and the external runtime. These are explicit liveness
conditions, not universal promises about future network policy.
