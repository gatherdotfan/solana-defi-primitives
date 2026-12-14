# Inbound CPI runtime boundary review

Reviewed 2026-12-14. This is a read-only comparison of the project’s pinned
runtime source with the assumptions of its Lean inbound-CPI proofs. It is not
a proof of Agave, a network feature-activation claim, or a change to Vault design.

## Exact source

`tests/Cargo.lock` pins `solana-program-runtime` and
`solana-transaction-context` 4.3.2. Both downloaded crate VCS records identify
Agave commit `a203300045b405f86c9c84308b2eae76af69ac3b`. Registry checksums are:

- program-runtime: `88c8bc45f8c07f5eb88dd0621e1ec4541accfaa33c0bdf03de40082e88ee5f49`
- transaction-context: `90ba8f4584068bd24a2ccb2a41a737f7e5c8ee752dc8dee2a7b1d0ee3e34d55b`

Sources below are relative to that Agave commit. Local copies were inspected in
`~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/`.

## What the actual runtime enforces

1. In `program-runtime/src/cpi.rs:405–523`, C `SolAccountInfo` translation checks
   key, owner, lamports and data pointers against authoritative serialized-account
   metadata **when `syscall_parameter_address_restrictions` is enabled**. The
   same feature rejects the AccountInfo length pointer at or above
   `MM_INPUT_START` (lines 488–497). That is a genuine conditional runtime origin
   for an AccountInfo length field outside serialized account memory.
2. Before processing the callee, CPI synchronizes the caller’s AccountInfo into
   an authoritative borrowed account under the **current caller instruction**
   context (`cpi.rs:814–841`; the alternate feature branch is at 1060–1076).
   `update_callee_account` (1108–1177) compares the descriptor’s length against
   authoritative account length. Changed lengths pass through `set_data_length`,
   or through resize/data-copy validation in the older memory-layout branch.
3. `transaction-context/src/instruction_accounts.rs:197–207,329–360` requires
   writability and ownership by the current program for resize/data changes.
   Consequently an unrelated caller cannot admit a CPI by changing a Vault’s
   **authoritative** data length. `set_lamports` (120–143) similarly prevents a
   non-owner debit and any read-only balance change.
4. Return synchronization (`cpi.rs:1235–1320`) writes authoritative length back
   to both AccountInfo and serialized-header length when AccountInfo length
   changes. It does not unconditionally rewrite a mismatching raw header.
5. The serialized header is not universally read-only: the serializer emits
   its buffer regions with mutable pointers (`serialization.rs:209–216`).
   Final ABI-v1 deserialization reads raw header length and applies resize/data
   ownership checks (`serialization.rs:612–697`). VM success is composed with
   this deserialization result (`vm.rs:477–487`). Thus a raw-header modification
   that would resize a foreign account cannot survive successful outer
   completion, even though no unconditional CPI-entry header-equality check was
   found. Direct account-data mapping has its own ownership-dependent memory
   permissions (`serialization.rs:55–70`); that does not make all metadata
   immutable.

## Precise Lean model gap

The pinned lean-svm `Runtime.cpiAccountInfosValid` checks canonical relative
pointers and membership in the caller slot table. It does **not** check the
AccountInfo length field is below account memory, or compare decoded data length
with the serialized header or an authoritative account object.
`cpiCommittedWritebackOk` checks lamport conservation and allowed owner changes;
it does not add those missing length checks. The SDK’s `serializeTx` and
`withCalleeLinkedCpi` route does not by itself install the complete Agave
pre-CPI/final-deserialization ownership validation around arbitrary caller code.

Therefore `InboundCommit.SlotInput.headerLength` and the inbound writeback
geometry remain **explicit hypotheses**, not facts derived from SDK admission.
The inspected Agave source supports authoritative-state ownership constraints,
but does not justify strengthening them into raw-header coherence at every
intermediate VM point. This is a model/adapter coverage gap; it is not evidence
of a reachable Vault contract defect.

## Sound trace scope and remaining work

A repeated-CPI proof must retain one caller VM’s memory and original slot
addresses, then commit once at enclosing completion. Reserializing a Chain after
each CPI would silently change that execution model. `InboundSite.Installed`
keeps one actual installed callee handler and captured environment across calls.

Existing checked per-call lemmas derive actual Vault execution, signer linkage,
exact debit/credit, immutable writeback and rollback. Their geometry/provenance
premises are stated. Complete arbitrary inbound closure additionally needs an
adapter for authoritative caller account state, pre-CPI synchronization and
final deserialization (including rollback), or a proved restricted caller
integration that maintains these premises. No such adapter or universal
arbitrary-caller theorem is claimed here. The generic PDA-authority-specific
`CalleeContract` is also unsuitable for ordinary original transaction signers;
its exclusion is separately proved in `InboundCpi`.

## Checked same-VM proof slice

The following six project modules passed `lean -DwarningAsError=true` after this
review: `InboundSite`, `InboundSiteFrame`, `InboundVmTrace`, `InboundVmCommit`,
`InboundSiteAuthorization`, and `InboundVmAuthorization`. Their 15 public
proof theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`; some use fewer).

The trace relation contains actual `sysInvokeSignedC` outcomes, with cumulative
amounts read from actual instruction memory. It derives immutable Vault fields,
exact cumulative debit and recipient credit, error rollback, and preservation
of the authenticated caller privilege table. `InboundVmCommit.vault_commit`
performs one real final `commitTx` using the original caller serialization.
`InboundVmAuthorization.after_trace` transports all original stored keys and
recipient through the prefix, then derives original transaction signer and
recipient binding for the next successful actual call.

This is deliberately a restricted integration theorem: it assumes stable input
account geometry and initial raw-header coherence, and its transitions are
Vault withdrawals or rejected syscalls. It does not contain arbitrary caller
instructions or successful fallback-program calls. Account-key identity at the
call site remains an explicit provenance condition. The existence of a
nonempty arbitrary-caller CPI execution satisfying all these conditions is not
proved by the reflexive trace constructor. These facts must not be presented as
universal inbound CPI closure or a proof of Agave validation.

## Authoritative synchronization adapter (subsequent checked work)

Eight additional modules now remove raw-header coherence from the new content
trace and derive final header validity from a separate runtime adapter:

- `AgaveAccountAdapter` is a hand-formalized successful-state projection of the
  pinned setter sequence. It keeps descriptor and raw-header observations
  separate; errors are erased to `none`. The profile explicitly requires
  `virtual_address_space_adjustments=true`; direct/copied data mapping is a
  parameter. Global resize-budget admission and maximum lengths are parameters.
  This is not Rust extraction or a proof of the deployed Agave binary.
- `AgaveForeignAccount` proves that successful descriptor synchronization gives
  authoritative data length, owner/data preservation and no caller debit.
  Final deserialization derives final raw-header length independently. It also
  proves unchanged-account acceptance and wrong-length rejection, so these
  adapter acceptance predicates are not vacuous.
- `InboundContent` and `InboundContentTrace` prove actual callee writeback and
  repeated actual syscall content/accounting **without any raw-header length
  coherence premise**, including initially dirty headers. They intentionally do
  not claim raw headers themselves remain unchanged.
- `InboundAuthoritative` and `InboundAuthoritativeTrace` construct the
  authoritative post-account from `readChainAcctFromSlot` on each real executed
  callee, then lift the actual repeated-VM trace to those account records.
  Desired immutable outputs are derived, not transition premises.
- `InboundAgaveBoundary.synchronize_calls_finalize` composes descriptor
  synchronization, this lifted execution trace, and independent final header
  deserialization. It distinguishes admitted pre-CPI credits from actual Vault
  withdrawal amounts. The resulting final-header length is a conclusion.
- `InboundAgaveCommit.vault_commit` uses that modeled final acceptance to supply
  the length required by the real one-time `commitTx` readback.

All eight modules passed strict warning-as-error Lean checks. Their 20 public
proof theorems use only standard Lean axioms. No SDK, Vault implementation,
design, or whitepaper changes were made.

The external boundary is now narrower and more explicit, not eliminated:
original protected data, canonical pointer/account identity, feature activation,
Agave-to-adapter correspondence and final enclosing-transaction rollback still
require runtime integration evidence. The new trace still covers actual Vault
withdrawal calls and rejected SDK syscalls; arbitrary intervening caller
instructions and successful fallback callees are not covered. The adapter does
not model every VM-memory mutation performed by host code on failing paths, and
its `none` is not a claim that Agave exposes a catchable CPI status with an
unchanged VM. The pinned `cpi_common` propagates host/callee errors via `?`
(`cpi.rs:840–841`) and returns `SUCCESS` only on its successful path (line 890).
Persistent rollback must be composed at the enclosing runtime boundary.

In particular, the previous `SlotInput.headerLength` premise remains in older
coherence-based APIs, but is **not** required by the new content/authoritative
adapter path. Neither path establishes universal arbitrary-caller CPI closure.

## Caller continuation, fallback and enclosing rollback layer

Four additional checked modules extend coverage at the authoritative-account
runtime abstraction. Their 14 public theorem axiom censuses use only standard
Lean axioms; no proof limits or SDK definitions were changed.

`AgaveCallerOperations` interprets lamport, owner, data, resize, executable,
synchronization and final-deserialization operations through the reviewed
setter guards. Its `foreign_effect` and `chain_effect` **derive** preservation of
owner/data/executable and absence of foreign debit. They do not accept a desired
owner-rule postcondition as a premise. The executable setter follows the pinned
`instruction_accounts.rs:286–310` rent/ownership/writability checks. Writability,
rent and budget inputs remain runtime parameters; the foreign-account theorem
holds uniformly for their values. `credit_admitted` proves this operation
relation admits actual credits.

`AgaveNestedTrace` composes arbitrary groupings of these caller/fallback
operations with actual Vault `executeChainTxn` invocations and enclosing abort.
Signer provenance originates in transaction membership or actual SDK
`cpiSignedBySeeds` verification, and can be inherited through arbitrary callers.
Its induction proves immutable Vault contents, positivity, exact debit/credit
accounting and original transaction authority. Without an original transaction
signature, no modeled nested composition can debit the Vault. The real Vault
handler is executed on authoritative callee serialization; no Vault transition
logic is duplicated. `actual_call_trace` constructs an edge for every bounded
real Vault invocation without presupposing handler success.

`AgaveCreationTrace.preserves` starts this abstraction at actual public creation.
It derives initial owner/data/keys/balance from the existing construction proof,
and derives original keys' ordinary status from the actual creation signer
bytes plus the external signature verifier's ordinary-key guarantee. It does
not assume an initialized Vault or protected initial VM data.

`InboundEnclosingRollback` additionally proves the **actual SDK** enclosing
transaction result for arbitrary caller code with the real linked Vault hook.
Any enclosing error returns the entire original Chain. Its
`continuation_failure` handles a successful arbitrary prefix followed by an
actual failing continuation, so earlier successful CPI effects are discarded.
It requires no invariant, pointer-geometry or protected-data premise. The
successful case commits once using the original enclosing transaction layout.

### Exact remaining universal-coverage obligation

The authoritative operation model is not a theorem that every arbitrary Agave
bytecode/syscall trace refines it. It is also not a theorem that every arbitrary
**unchecked SDK** caller is safe. The pinned SDK `rawStoreU8`/`rawStoreU64`
(`Runtime.lean:1329–1339`) directly update memory, and `commitAcctsGo`
(`Verify/World.lean:916–926`) checks transaction writability/duplicates rather
than an account-owner direct-diff guard. These definitions alone do not provide
Agave's foreign-memory permissions and pre/final synchronization boundary.

The pinned VAS Agave serializer supplies separate account-data regions and
applies ownership-dependent permissions for both copied and direct mappings
(`serialization.rs:148–188`, `modify_memory_region_of_account` at 23–52 and
`create_memory_region_of_account` at 55–70). This supports the intended runtime
abstraction but is still reviewed Rust correspondence, not kernel-proved Rust
semantics. Closing universal deployed-runtime coverage requires that refinement,
including pointer/account identity, memory access checks, syscall coverage,
call-stack and signer propagation, feature activation, and atomic transaction
commit/rollback. The abstraction deliberately permits more foreign-account
credits and more call groupings than a complete transaction implementation; it
does not claim global transaction conservation or exact program-specific
admission for unrelated builtins.

This layer therefore removes protected initial VM data and raw-header
coherence from the authoritative trace theorem, while keeping the missing
execution-to-runtime-model bridge explicit. It must not be reported as a proof
of all unrestricted SDK caller code or the complete deployed Agave binary.

## Narrow per-invocation ABI-v1 boundary

`AgaveWithdrawalBoundary.lean` packages an exact, smaller boundary for opcode 1.
Its `invocation` theorem proves termination of the actual extracted Mono source
with the actual public Lean entrypoint's status, memory and metadata. For every
result it derives either the successful withdrawal policy, precise debit/credit,
positive effective reserve and complete account-memory frame, or a complete
rejection account-memory frame. There is no success or halting premise in this
all-outcome theorem. Instruction count/length, authorization, Rent-policy and
arithmetic rejections remain covered.

The input premise is `ValidSerializedInput` plus stack bounds/alignment and the
opcode byte. It is **not** equality with `serializeTx`. `AccountSnapshot` binds
only the actual callee account key, owner, lamports, authoritative data length
and data bytes, with a no-wrap bound. `public_authoritative_success` connects
these snapshots and an actual public success to the stored original key,
verified transaction signer provenance, permanently fixed recipient and exact
account balances. PDA-only signer provenance cannot satisfy an ordinary stored
key. The original-key ordinary status comes from creation/runtime signature
provenance; the snapshot cannot establish that historical fact by itself.

This distinction is necessary even for correctly serialized normal inputs.
Pinned `solana-program-runtime-4.3.2/src/serialization.rs:550–612` writes
`rent_epoch = u64::MAX` after each nonduplicate account's data/reserved area.
The pinned SDK's `Verify/World.lean:249–266` `slotByte` writes zero after data,
including those eight bytes. Complete Agave/SDK input-buffer equality would
therefore be false. `ValidAccSlot` and `ValidSerializedInput` do not constrain
rent_epoch or padding, and the actual Vault parser skips them. The new theorem
accepts their differing values without a special-case replacement or an
assumption that unused bytes agree. Optional appended account-pointer arrays
are likewise outside the fields claimed here. The pinned VM sets register 1 to
`MM_INPUT_START` (`vm.rs:312`) and separately sets register 2 to the instruction
data offset.

The pinned CPI preparation code supplies the intended provenance interface:
`invoke_context.rs:349–459` resolves authoritative transaction account identities,
merges duplicate privileges, rejects writable escalation, and permits a callee
signer only when inherited from the caller or supplied among derived PDA
signers. `serialization.rs` then reads the authoritative borrowed account fields.
These are reviewed Rust facts supporting the adapter; this project has not
extracted that Rust implementation into Lean or proved its loops/memory mapping.

The exact remaining external boundary is therefore: Agave ABI-v1 field/data
serialization and account identity; transaction signature verification and
nested signer/privilege propagation; authoritative pre-CPI synchronization;
active feature flags and memory mapping permissions; the compiled artifact and
interpreter/host execution correspondence; final account writeback and enclosing
transaction atomicity. The checked authoritative setter/trace and same-VM
writeback leaves cover their stated Lean models, not all arbitrary Rust bytecode
or syscall executions. Source-to-Mono termination alone is not machine execution
or deployed-runtime closure. No equality between a caller's old raw length word
and the authoritative account length was introduced. No Vault design, whitepaper,
core program or SDK definitions changed for this boundary.
