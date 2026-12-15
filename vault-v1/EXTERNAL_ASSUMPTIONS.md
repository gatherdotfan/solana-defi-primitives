# External assumptions and release facts

Recorded 15 December 2026. These are boundaries of the proof, not extra axioms
that assume a Vault safety conclusion. `VaultV1/Assumptions.lean` introduces no
axioms. An observed deployment fact is a snapshot, not an eternal runtime promise.

| Boundary | Required statement | Evidence and remaining limit |
| --- | --- | --- |
| Transaction signatures | Runtime signer privileges originate from verified transaction signatures; ordinary original keys cannot be supplied by PDA signing. | Signed transactions run with signature verification in LiteSVM and the local validator. `AgaveNestedTrace.ordinary_signer` proves the model implication from the explicit on-curve premise. Ed25519 verification and its correspondence to that premise remain external. |
| PDA cryptography | SHA-256, curve rejection, canonical bump search, and seed encoding agree with the runtime. | Concrete SDK PDA semantics and reached descriptor/seed-visibility proofs are checked. No global PDA/hash injectivity assumption is introduced. Cryptographic implementation correctness and collision resistance are not proved by these Vault theorems. |
| Serialization and privileges | Authoritative account identity, ownership, writable flags, signer inheritance, and Instructions-sysvar contents are supplied by the transaction processor. | `ValidSerializedInput` describes layout only. Caller-slot provenance, the serializer adapter, and host contracts have distinct obligations. Test-generated account bytes do not establish this boundary for arbitrary live transactions. |
| Agave account operations | Account setters, pre-CPI synchronization, deserialization, and enclosing rollback match the reviewed model. | The hand-formalized adapter names Agave `a203300045b405f86c9c84308b2eae76af69ac3b`. The executed local validator is **4.1.2**, source prefix `182084b8`, binary SHA-256 `aa0fd7ccc9300a29e5bea0a4bc65b9de5a103b111bc09c654983494040e8eaf8`. These are different pins; the local test is not a binary-refinement proof of the adapter. |
| Runtime features and resource limits | Active feature set, pointer translation, compute limits, allocation budget, and rent behavior satisfy each theorem's stated premises. | Each local run records `getVersion`, the local genesis hash, command, program bytes, and transactions. No production feature-set correspondence or universal resource sufficiency is claimed. Native host aborts remain explicit until related to machine abort and transaction rollback. |
| Native System CPI | Allocate/Assign behavior and writeback agree with the pinned native processor. | Source/native contracts are checked, and creation executes both CPIs in real validator tests. Reached source marshalling images, System-key guards, Allocate native inputs and its seed-descriptor preservation are proved. Nested seed visibility, remaining reader obligations and Assign native inputs are still open. They must not be added as assumed Vault invariants. |
| Squads local integration | The local dependency is the production-feature build of source `3a39735d0c56249bf2ce4b16b3229d7be87ad55f`. | The local ELF is 806,344 bytes, SHA-256 `26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769`. Runtime and local-validator gates reject another ELF. The source checkout was clean when rechecked. Only the global ProgramConfig is a local genesis fixture; multisig/proposals/transactions are created through Squads instructions. |
| Squads deployed identity | The selected cluster's program account, ProgramData, executable bytes, and authority state match the dependency accepted for release. | A finalized **mainnet-beta** observation at slot **481745741** found program `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`, ProgramData `Fy3YMJCvwbAXUgUM5b91ucUVA3jYzwWLHL3MwBqKsh8n`, deployment slot **302582236**, and no upgrade authority. Its 1,470,416-byte payload SHA-256 is `dec8d3e0fae58c7c8f2416e5f67c25e673f047afd6dd2bba4a47e0b29a01d34c`. It **does not match** the local build, even allowing zero padding. This does not establish a behavioral defect, but binary equivalence is unresolved. Raw same-context account responses and decoding results are under local `reviews/evidence-2026-12-15/`. Devnet has not been checked by this observation. |
| Recipient spending | After receipt, Squads' own policy and historical state govern spending. | Local tests execute a proposal, two approvals, and a real custody-PDA System transfer. They do not prove all Squads behaviors, absence of spending limits, or future recipient policy. |
| Vault release identity and authority | Before production capital, the deployed Vault bytes match the approved artifact and upgrade authority is permanently absent. | **Deferred by the requested rollout order:** local validator, then devnet testing/fixes, then final immutability. No external Vault deployment or authority revocation was performed. Local programs retain upgrade authorities, verified from ProgramData. |

The mainnet snapshot is a dependency observation, not a Vault deployment and not
an endorsement of production readiness. Loader-v3 programs are immutable when
their upgrade authority is absent; see the [official deployment semantics](https://solana.com/docs/core/programs/program-deployment).
RPC responses remain evidence obtained from the endpoint, not independently
verified consensus proofs.

## Required rollout order

1. Run the source, strict artifact, fixture runtime, full fuzz, and real local
   validator checks; review failures and unresolved proof obligations.
2. When ready, choose the devnet program ID and deploy an upgradeable test build.
   Verify deployed bytes, run the signed lifecycle scenarios, and fix issues.
3. Rebuild, repeat the relevant verification and independent review, then perform
   the final immutable release as a separate, explicitly authorized action.

This sequencing does not change the whitepaper's custody design or its requirement
for immutability before accepting real capital. Local testing may proceed while
the final production release gate remains closed.
