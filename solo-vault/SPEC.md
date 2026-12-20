# Solo Vault specification — version 1

Native-SOL custody with one immutable withdrawal authority, optional distinct
backup authority, and one immutable recipient. Anyone may deposit through the
System Program. Either enabled authority can withdraw exact positive amounts,
only to the recipient. There is no close, rotation, recovery, fee, or admin
instruction. Upgrade immutability requires deployment-time authority revocation;
absence of an upgrade instruction in this program is not sufficient.

## Accounts and wire format

All integers are unsigned little-endian. Exact lengths and exact account counts
are required. All supplied addresses must be pairwise distinct, including the
System Program. Required writable/signer privileges are checked; additional
privileges are allowed because transaction compilation merges privileges.
Authorities need not be System-owned or on-curve; runtime-authenticated CPI
signers are supported. The recipient need not sign or be on-curve.

CreateVault: exactly 10 bytes: `0:u8 | vault_id:u64 | backup_enabled:u8`.
The flag must be 0 or 1. No caller-supplied bump.

| Index | Account | Required privileges |
|---|---|---|
| 0 | Canonical vault PDA | writable |
| 1 | Fixed recipient | none |
| 2 | Primary authority | signer |
| 3 | System Program (`11111111111111111111111111111111`) | executable |
| 4 | Backup authority, present iff flag = 1 | signer |

PDA seeds: `[b"solo-vault", recipient.as_bytes(), vault_id.to_le_bytes()]`,
under the executing program ID. The canonical bump is derived internally.
Vault must be System-owned, empty, non-executable and prefunded with
`lamports >= current_rent_reserve(115) && lamports > 0`. Excess prefunding is
accepted. Recipient must be System-owned, empty and non-executable **at creation
only**. Distinctness enforces recipient != primary, recipient != backup,
primary != backup, and recipient != vault. The program performs signed System
Allocate(115), then Assign(program_id), then writes state. No payer account or
Transfer CPI. Prefunding may be an earlier System transfer in the same transaction.
A vault already owned by this program is rejected as AlreadyInitialized.

Withdraw: exactly 9 bytes: `1:u8 | amount:u64`.

| Index | Account | Required privileges |
|---|---|---|
| 0 | Vault | writable |
| 1 | Stored recipient | writable |
| 2 | Primary or enabled backup | signer |

Check vault ownership, non-executable status, exact state encoding, recipient
address, authorization and canonical PDA including stored bump. Recipient
ownership, data length and executable status are **not rechecked**. Runtime
restrictions still apply. Read the current rent reserve. Reject zero amount;
checked subtraction must succeed, and resulting vault balance must be at least
the reserve and strictly positive. Checked recipient addition must not overflow.
Only after all checks, write both lamport balances. No state bytes are changed.
"Full withdrawal" means all spendable lamports, leaving the required reserve.

A different caller can occupy an unused (recipient, vault_id) first: recipient
consent is intentionally absent. Clients must verify the stored authorities and
configuration before funding an existing vault; select another ID on collision.
A prefund+create transaction rolls back its prefund if creation fails, unlike
funding an address in an earlier transaction.

## State: exactly 115 bytes

| Offset | Size | Meaning |
|---|---|---|
| 0 | 8 | ASCII `SOLOVLT1` |
| 8 | 1 | version = 1 |
| 9 | 1 | backup flag = 0 or 1 |
| 10 | 32 | recipient |
| 42 | 32 | primary authority |
| 74 | 32 | backup, all zero when disabled |
| 106 | 8 | vault_id, LE |
| 114 | 1 | canonical bump |

No padding or reserved bytes. Decode rejects nonzero disabled-backup bytes,
invalid header/flag/length and non-distinct configured keys. Fixed-offset copies
avoid alignment assumptions and unsafe struct casts.

## Deterministic errors and ordering

Custom error numbers are stable. Decode precedes account count, then duplicate
checks, then instruction-specific validation in the order above. For withdrawals,
privileges precede vault/state checks, recipient precedes authorization, PDA
precedes rent/arithmetic, and subtraction/reserve precede recipient overflow.
For creation, privileges precede System validation, recipient validation, vault
validation, PDA validation and reserve. Runtime/sysvar/CPI errors propagate.
Failures roll back program effects under the Solana transaction runtime; network
transaction fees are outside the vault invariant.

| Code | Name |
|---|---|
| 1 | InvalidInstruction (including all trailing bytes) |
| 2 | AccountCount |
| 3 | Duplicate |
| 4 | NotWritable |
| 5 | MissingSignature |
| 6 | InvalidSystem |
| 7 | InvalidRecipient |
| 8 | AlreadyInitialized |
| 9 | InvalidVault |
| 10 | InvalidState |
| 11 | InvalidPda |
| 12 | Unauthorized |
| 13 | ZeroAmount |
| 14 | InsufficientFunds |
| 15 | Reserve |
| 16 | Overflow |

## Invariants and liveness

Initialized configuration never changes. Successful withdrawals require an
enabled signer, credit only the fixed recipient, preserve vault+recipient total,
and leave a positive rent reserve. Reinitialization is impossible. A backup has
the same withdrawal power as the primary, not permission to redirect funds.
Losing all enabled authority keys locks funds. Losing recipient control is not
recoverable. A future increase in rent may require another deposit before a
withdrawal; no guarantee is made against runtime rule changes or recipient
spending policies. Unsolicited tokens have no recovery mechanism.

## Client requirements (not implemented on-chain)

Confirm recipient address explicitly. Before substantial funding, guide a small
deposit, withdrawal, receipt check and verification that funds can be spent from
the recipient. Keep cold-wallet signing optional during vault creation. These
are UI safeguards, not contract guarantees. This deliverable contains no UI.

A fresh, unfunded recipient can pass creation but cannot necessarily receive a
one-lamport test withdrawal: the runtime may reject its resulting balance as
insufficient for rent. Before choosing the test amount, fetch the recipient's
current account state and query the cluster's current minimum balance for its
data size (`getMinimumBalanceForRentExemption`; size 0 for an absent wallet).
For an unfunded recipient, make the first credit at least that minimum and
strictly positive, or fund the recipient separately first. Do not hardcode the
minimum from a test result. Fund the vault sufficiently to cover the test
withdrawal **plus its own current reserve**. Account for transaction fees in the
payer separately, and simulate the complete transaction against current state.
These checks improve onboarding; they cannot guarantee future runtime acceptance.
