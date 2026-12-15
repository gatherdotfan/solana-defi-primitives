# Runtime and deployment assumptions

Vault theorems use explicit runtime and environment hypotheses. These are not
additional axioms assuming a Vault safety conclusion. `VaultV1/Assumptions.lean`
introduces no axioms. Deployment observations apply to a particular cluster and
slot; they are not timeless guarantees.

| Boundary | Required relationship |
| --- | --- |
| Transaction signatures | Runtime signer privileges originate from verified transaction signatures. Ordinary original keys cannot be supplied by PDA signing. |
| PDA cryptography | SHA-256, curve rejection, canonical bump search and seed encoding agree with the runtime. No global PDA or hash injectivity premise is introduced. |
| Serialization and privileges | The transaction processor supplies authoritative account identity, ownership, writable flags, signer inheritance and Instructions-sysvar contents. Layout validity alone does not establish their authenticity. |
| Account processing | Account setters, pre-CPI synchronization, deserialization, commit and enclosing rollback agree with the execution model used by each theorem. |
| Runtime features and limits | Pointer translation, compute limits, allocation budgets and rent behavior satisfy the stated theorem premises. Resource failure and transaction rollback must be accounted for. |
| Native System CPI | Allocate/Assign behavior and writeback agree with the native processor. Memory footprints and signer-seed decoding use their explicit bounds. |
| Squads dependency | The accepted executable and configuration match the selected deployment. The test artifact pin is specified in the toolchain guide. Source revision, executable identity and deployed authority are separate facts. |
| Recipient spending | After receipt, Squads' own policy and historical state govern spending. Vault does not restrict historical spending limits, approvals or later recipient policy changes. |
| Vault release identity | Deployed bytes match the approved artifact. Production upgrade authority is permanently absent before accepting real capital. |

The formal adapter names Agave revision
`a203300045b405f86c9c84308b2eae76af69ac3b`. The local-validator runner uses the
installed validator and records its version and executable hash. A test on another
version does not establish refinement of that adapter.

Cryptographic implementation correctness, signature verification, consensus and
transaction inclusion are external to these Vault proofs. An RPC response is an
observation from its endpoint, not an independently verified consensus proof.
