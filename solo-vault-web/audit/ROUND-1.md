# Solo Vault web app audit — round 1

**Remediation update:** SVW-01, SVW-02 and SVW-03 now have implementation fixes
and passing regression tests. See [remediation](REMEDIATION-1.md). The findings
and hashes below describe the original reviewed snapshot, before those fixes.

Date: 2026-12-20. Scope: `solo-vault-web/` local working tree (not committed).
Review covered wallet discovery and signing, address/configuration handling,
transaction preparation/submission/confirmation, RPC trust, rendering, local
server boundaries, and dependency advisories. No live transactions were sent.
No application or contract fixes were applied. `vault-v1/` was untouched.

## Result

Three reproduced bugs: two medium severity and one low severity. No critical
fund-redirection exploit or transaction-message replacement bypass was found
within this review. This is not a guarantee of absence, and vendor extensions
were not independently audited or exercised.

### SVW-01 — Medium: confirmation RPC errors discard a submitted transaction's identity

Location: `src/rpc.ts:198-221`; UI: `src/main.ts:175-185,280-283`.

`sendTransaction` is wrapped with an uncertainty message including the locally
computed signature. The subsequent polling loop is not. If submission succeeds
and `getSignatureStatuses` or `getBlockHeight` fails, the raw RPC error reaches
the user without the signature. The Explorer link is only populated after
confirmation, and buttons are re-enabled. An HTTP error can literally instruct
“Try again later” even though the operation may already have landed.

Reproduced with the actual `DevnetRpc.send`: a correctly signed transaction,
successful mocked submission returning its exact signature, then a mocked HTTP
503 polling error. Observed result: generic error, no signature. No network
transaction was necessary to reproduce the loss of tracking information.

Impact: a user can unknowingly create a fresh deposit/withdrawal transaction and
repeat an already accepted operation. Automatic duplicate execution was not
observed or claimed. Reinitialization protects creation, but deposits and
withdrawals are not idempotent.

Fix: persist/display the pending signature before sending, preserve it across
all polling errors and page reloads, distinguish pending/unknown/failed/confirmed
outcomes, and resolve an unknown outcome before constructing a new transaction.
Retrying an identical signed transaction is different from building a new one.
A successful RPC submission is not confirmation; see the
[official sendTransaction documentation](https://solana.com/developers/docs/rpc/http/sendtransaction).

### SVW-02 — Medium: stale async load can select a different vault than the address field

Location: `src/main.ts:345-351,380-383`; action use: `395,410`.

The busy guard disables buttons, but the vault-address input remains editable.
Start loading vault A, change the input to B before the request completes, and
let A's response arrive. The input handler clears `loaded`, but the outstanding
load subsequently restores A and shows its actionable details. The address field
still says B. Deposit/withdrawal uses `loaded.address`, so it targets A.

Reproduced by executing the actual `main.ts` handler code in a minimal DOM model
and controlling the RPC promise. Final state: input B, loaded A, controls shown.
This is not a full browser or on-chain reproduction. The review dialog shows A's
actual address and the contract still confines withdrawals to A's recipient;
those controls limit impact but do not fix the misleading selection.

Fix: capture the requested address and a monotonically increasing load token;
discard stale results if either changes. Clear/hide prior state on every change.
Optionally disable the address field while loading. Display the loaded PDA with
its details and verify input/loaded identity before enabling financial actions.

### SVW-03 — Low: disappearing backup silently becomes an intentional no-backup configuration

Location: `src/main.ts:140-159,203-215,294-303`.

The optional backup selector is rebuilt with “No backup” as its first/default
option. If its selected account disconnects or changes, the selection is lost.
Creation then treats that empty selection as an intentional request to disable
backup, without an explicit decision to remove it.

Reproduced with the actual account-rendering code: selected backup -> remove
that account -> rebuild -> empty selection -> creation lookup returns undefined.
The generic account-change message and the review dialog's “Backup: None” are
mitigations; this is not silent transaction tampering or an authorization bypass.

Impact: an inattentive user could create an immutable configuration without the
liveness protection they selected. The contract has no way to add it afterward.

Fix: preserve the desired backup address as separate state, mark it disconnected,
and block creation until it reconnects or the user explicitly removes it.

## Spoofing and security boundaries

- **Provider branding is not authentication.** `main.ts:83-85` picks a provider
  by its self-reported name. A local test registered a mock provider named
  `Phantom`; it was accepted by discovery/name matching. The wallet name and icon
  are fields supplied by the provider in the
  [Wallet Standard interface](https://github.com/wallet-standard/wallet-standard/blob/master/packages/core/base/src/wallet.ts).
  This requires a malicious provider/script/extension already present in the
  page context; it does not demonstrate a remote attacker can replace a wallet
  through a recipient field or RPC response. Switching to Wallet Adapter alone
  does not authenticate these same metadata fields. Do not label a provider as
  verified based on its name/logo. Detect duplicate-name providers and fail
  closed rather than taking the first; verify the signing address in the real
  trusted wallet UI. Browser/extension integrity remains an assumption.
- **Transaction substitution:** the signer bridge compares all returned message
  bytes to the reviewed message, accepts only the requested account's signature,
  preserves earlier signatures, and runs signature-verifying simulation before
  broadcasting. The existing negative test rejects changed message bytes. No
  bypass was found. Compromised providers can still lie about their own identity;
  these checks are not a provider-authentication mechanism.
- **Rendering:** the only `innerHTML` assignment is a fixed application template.
  Recipient/authority/account/log/error values are inserted through `textContent`
  or `Option`, and Explorer URLs use a fixed host plus encoding. No user/RPC-value
  HTML injection path was identified. Provider icon metadata is trusted as an
  image URL; enforce expected data-image formats as additional hardening.
- **RPC:** endpoints are fixed to devnet, the genesis is checked before preparing
  transactions, and state decoding validates owner/layout/PDA. An RPC response is
  still trusted evidence, not an independently verified ledger proof. A hostile
  RPC could lie about balances/state/simulation; no custom RPC URL input was found.
- **Local keys:** browser source does not import the Node lifecycle script or
  read deployer keys. Vite restricts filesystem access to the app directory;
  this round's HTTP probe of the root wallet path returned 403 without printing
  its contents. Dependencies, builds, keys and temporary artifacts stay ignored.
- **Deployment:** authority is intentionally retained. This web audit does not
  certify the deployed program's immutability or re-audit the contract.

## Verification and reproducibility

- Existing client suite: **11/11 passed** (including mock wallet signing).
- Production TypeScript/Vite build: **passed**.
- `npm audit --json`: **0 reported advisories** at the time of this review;
  this does not prove dependencies are vulnerability-free.
- Audit characterization suite: **4/4 passed**, reproducing the three bugs and
  the provider-name trust boundary. These tests intentionally assert the current
  problematic behavior. Convert them to desired-behavior regression tests when
  applying fixes; do not mistake a passing characterization for a fixed bug.

From `solo-vault-web/`:

```sh
npm test
npm run build
npm audit
npx --no-install tsx --test tests/audit-regressions.test.ts
```

The original characterizations have been converted to regression tests in
`tests/audit-regressions.test.ts`; the command above runs the fixed-behavior checks.

The UI reproductions execute the real entrypoint with stub DOM/RPC objects,
without adding a browser automation dependency or connecting real extensions.
Temporary `dist/` output was removed after validation. The app source is unchanged.

### Reviewed source hashes (SHA-256)

| File                | Hash                                                               |
| ------------------- | ------------------------------------------------------------------ |
| `src/main.ts`       | `fae5cffc3fe07bf0f78525b41c98dab4d8a738fb73bcb575dc4c5f4631e1d662` |
| `src/rpc.ts`        | `7df372287f576731d795863c5dcca81c9e48d5f15cf509243c0e6561be3548d3` |
| `src/wallet.ts`     | `cc8a08226e4058ee5ecc4c983b5c724159615c2a4cafcc634775e55a811e5fb3` |
| `src/vault.ts`      | `106c4ddd5e8b4e3327586e40aee8b34afef46f6ffb4693421d5d3f70fdc4b0c2` |
| `package-lock.json` | `545b8d442e3a8cf7e15571c8f087d130d7229e1bd3ec8e8900124e2d0310d61f` |
