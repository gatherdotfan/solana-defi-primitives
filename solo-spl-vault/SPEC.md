# Solo SPL Vault — version 2

An immutable, single-mint classic SPL Token custody vault. Either fixed enabled
withdrawal authority may transfer exact positive amounts only to the fixed
recipient token account. Exactly two instructions; no admin, close, recovery,
rotation, delegation, fee or upgrade instruction. Deployment immutability also
requires revoking the loader upgrade authority and verifying that revocation.

## Addresses and accounts

Classic Token only: `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`.
Token-2022 and wrapped SOL are rejected. Canonical PDA seeds under the executing
program ID: `[b"solo-spl-vault", recipient_token_account, mint, vault_id_le_u64]`.
The canonical bump is derived internally. Different IDs permit multiple vaults
for the same recipient and mint.

CreateVault payload is exactly 10 bytes: `0:u8 | vault_id:u64 LE | backup_flag:u8`.
The flag must be 0 or 1. No trailing bytes.

| Index | Account | Required privileges |
|---|---|---|
| 0 | Vault state PDA | Writable |
| 1 | Fixed recipient token account | None |
| 2 | Mint | None |
| 3 | Vault token account | None |
| 4 | Primary authority | Signer |
| 5 | Classic Token program | Executable |
| 6 | System program | Executable |
| 7 | Backup, present iff enabled | Signer |

Withdraw payload is exactly 9 bytes: `1:u8 | amount:u64 LE`.

| Index | Account | Required privileges |
|---|---|---|
| 0 | Vault state PDA | None |
| 1 | Fixed recipient token account | Writable |
| 2 | Fixed mint | None |
| 3 | Fixed vault token account | Writable |
| 4 | Primary or enabled backup | Signer |
| 5 | Classic Token program | Executable |

Exact account counts and pairwise-distinct account addresses are mandatory.
Extra writable/signer privileges are permitted because transaction compilation
merges privileges. Authorities may be runtime-authenticated PDAs of other
programs. Recipient signatures are never required.

## Creation

Validate executable Token and System IDs. Mint must be non-executable,
classic-Token-owned, exactly 82 bytes, initialized, with valid COption tags;
reject the native mint. Store its decimals. Freeze authorities are accepted.
Recipient must be non-executable, classic-Token-owned, exactly 165 bytes,
initialized and unfrozen, match the mint, and have no native reserve. Its token
owner must differ from primary, enabled backup and vault PDA. Recipient delegates
and close authorities are permitted; they are outside vault custody policy.
Store the recipient token owner in immutable state; no owner signature is required.

The pre-created custody token account must meet the same token format/mint/state
checks and have token owner equal to the vault PDA, delegate None, delegated amount
zero and close authority None. Nonzero initial balances are accepted. None tags
are checked without requiring stale payload bytes behind None to be zero.

The state candidate must be System-owned, empty and non-executable. Program-owned
state is AlreadyInitialized. Require canonical PDA and lamports at least the
current Rent sysvar minimum for 212 bytes, and strictly positive. Signed System
Allocate(212), then Assign(program_id), then write immutable state. No payer or
funding CPI occurs inside this program.

## Withdrawal

Validate state ownership/non-executable status and exact state encoding. Require
stored recipient, mint and custody addresses, an enabled signer, canonical PDA
and stored bump. Recheck mint initialization and decimals; recheck recipient and
custody token formats, unfrozen status and mint. Recheck custody PDA owner,
**delegate None, delegated amount zero, and close authority None**, every time.
Require the current recipient token owner to equal the owner recorded at creation;
otherwise reject with `RecipientOwnerMismatch` before any CPI. Both the recipient
account address and its token owner are immutable vault configuration.

Reject zero amount, checked source underflow and checked destination overflow.
Invoke classic Token TransferChecked (tag 12) with source, mint, destination,
and vault PDA authority, signing with the canonical seeds and stored decimals.
No vault state bytes or lamports are changed. All token balances may be withdrawn,
including down to zero. State/token-account rent remains locked.

## State — exactly 212 bytes

| Offset | Bytes | Field |
|---|---|---|
| 0 | 8 | ASCII SOLOSPL2 |
| 8 | 1 | Version 2 |
| 9 | 1 | Backup flag 0 or 1 |
| 10 | 32 | Mint |
| 42 | 1 | Decimals |
| 43 | 32 | Recipient token account |
| 75 | 32 | Vault token account |
| 107 | 32 | Primary authority |
| 139 | 32 | Backup authority; zero when disabled |
| 171 | 8 | Vault ID, LE |
| 179 | 1 | Canonical bump |
| 180 | 32 | Recipient token owner at creation |

Decode rejects bad length/magic/version/flag, nonzero disabled-backup bytes,
and aliases among mint, recipient, custody, primary and enabled backup.
The stored recipient owner must differ from primary and enabled backup.
No padding, casts or allocator. The serialized layout is independent of Rust
struct layout.

## Stable errors and exact precedence

| Code | Error | Code | Error |
|---|---|---|---|
| 1 | InvalidInstruction | 11 | AlreadyInitialized |
| 2 | AccountCount | 12 | InvalidVault |
| 3 | Duplicate | 13 | InvalidState |
| 4 | NotWritable | 14 | InvalidPda |
| 5 | MissingSignature | 15 | Unauthorized |
| 6 | InvalidSystem | 16 | ZeroAmount |
| 7 | InvalidTokenProgram | 17 | Reserve |
| 8 | InvalidMint | 18 | DecimalsMismatch |
| 9 | InvalidRecipient | 19 | InsufficientFunds |
| 10 | InvalidVaultTokenAccount | 20 | Overflow |
| 21 | RecipientOwnerMismatch | | |

Common order: decode, count, duplicate addresses. Creation: writable state,
primary signature, optional backup signature, Token program, System program,
mint, recipient format/owner separation, custody checks, already initialized,
state candidate, canonical PDA, rent, CPIs, state write.
Withdrawal: recipient writable, custody writable, signer, Token program,
vault owner/executable, state decode, recipient address, mint address, custody
address, authorization, canonical PDA/bump, mint validity, decimals, recipient
format, recipient owner equality, custody format/permissions, zero amount, source subtraction, destination
addition, CPI. Thus malformed custody beats ZeroAmount, and malformed recipient
beats malformed custody. Sysvar, borrow and CPI failures propagate unchanged;
their error namespace is not this program's stable custom enum.

## Client setup and external risks

Pre-create a regular SPL account using System create-account + InitializeAccount3,
or a PDA-owned ATA. Both work: off-curve ATA owners are supported; JavaScript
helpers that require it should use `allowOwnerOffCurve = true`. The program does
not require or derive an ATA. Use the classic token program consistently.
Initialize token owner to the derived vault PDA and provide no delegate or close
authority. Prefer atomic token setup, state prefunding and CreateVault.

Anyone can occupy an unused (recipient, mint, ID) without recipient consent.
Verify stored authorities, mint, decimals, custody address, recipient and recipient owner before
material funding; use another ID on collision. Confirm the recipient address
out of band and execute a small deposit/withdraw/spend test first.

Mint freeze authority can freeze source or destination, blocking withdrawals;
thawing can restore liveness. Mint issuance/dilution, issuer policy and value are
external risks. Recipient owner can change, delegate spending or close the token
account. Closure or an owner change blocks withdrawals until a valid account with
the original owner exists again at the same address. A different owner at the
same address cannot receive withdrawals. Restoration requires the relevant
authority/account control and is not guaranteed. This check does not stop delegates
from spending received tokens or protect a compromised recipient owner.
No recovery or redirection exists. Losing all enabled authority control or
recipient control may permanently strand assets.

Anyone may deposit tokens directly through SPL Token; deposits do not call this
program. Tokens sent to other accounts owned by the vault PDA cannot be recovered
through this ABI. Unsolicited SOL on state or token accounts cannot be withdrawn.
Wrapped SOL belongs in a separate/native-SOL primitive. Network fees are outside
token conservation and are charged even for failed transactions. Solana runtime
transaction rollback is relied upon; runtime and token-program upgrades remain
external boundaries. Never describe a deployment as immutable until loader
upgrade-authority revocation and deployed ELF identity are verified off chain.

## Version compatibility

Version 2 uses 212 bytes, magic `SOLOSPL2` and version byte 2. Version 1's
180-byte state is rejected; there is no migration instruction. Instruction data,
account lists and PDA seeds are unchanged, but clients must use the new state
length and rent minimum. Do not upgrade a deployment containing funded version-1
vaults to this binary: those vaults would become unreadable. Use a separate program
deployment for version 2 if any version-1 vaults exist.

This policy is SPL-specific. Native `solo-vault` stores a destination address,
without a separate token-owner field. Its creation-only System-owner check remains
an intentional liveness choice; this change does not alter that contract.
