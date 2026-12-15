# Verification status

This work is not complete and must not be deployed as fully verified.

## Verification record

The latest complete `scripts/verify.sh source` gate passed: the pinned SDK
compiler/regressions, every shipped Lean module (1,155 build jobs), Rust formatting,
and Rust test compilation all passed with warnings treated as errors. The
integrated namespace audit checked 5,766 theorem declarations, including
private/generated helpers, with zero disallowed axioms or unconstrained
existentials. This is not a count of independent security guarantees.
The complete source/Rust gate log is
`/tmp/vault-source-gate-20261215-native-meta.log`.

This gate checks source/proof consistency and test compilation. It does not
close the remaining whole-program machine and runtime composition obligations,
and it does not rerun the separately recorded runtime/fuzz suites below.

- Lean builds with `lake build --wfail`; proof checking permits only ordinary
  kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Actual withdrawal handler safety and constructive execution: exact amount,
  authorization, recipient, nonwrapping balance changes, conservation, retained
  reserve, full/partial behavior, zero-rent behavior, account frame and all-error
  account-memory preservation.
- Complete two-opcode dispatch and empty/unknown instruction rejection.
- Persistent withdrawal traces from an existing program-owned Vault: complete
  state-data preservation and exact final balance plus withdrawals equals initial
  balance plus external credits. These use actual serialization, execution,
  commit and public dispatch. The scope is top-level withdrawals and the SDK's
  explicit external-ownership rules. The newer general trace below connects actual
  creation and all top-level calls; inbound CPI composition remains open.
- Persistent withdrawal writeback also proves exact recipient credit, unchanged
  recipient data/owner/executable status, conservation of the two account balances,
  and equality of every other account. `WithdrawalCommitFrame.public_transfer`
  connects these effects to public dispatch and the original stored authorization
  keys and destination. Fees and later recipient spending remain external.
- After any supported initialized-Vault trace, the actual public eight-account
  creation attempt rolls back. This includes arbitrary instruction bytes,
  signer lists and duplicate later account metas; the old account stays nonempty.
- Current Squads serialized policy validation and every-pair role checks.
- The extracted source execution now proves local accepted and rejected paths
  for the duplicate multisig marker, all four fixed Squads program-owner word
  checks, the executable-account guard, minimum account lengths, discriminator,
  zero authority-key words, 2-of-3 threshold, member count, distinct member
  keys, stored-member matches, and the three permission masks. Accepted and
  rejected paths for all three pairwise permission unions are also proved.
  The mask loads and all nine guards are now composed in order for every
  outcome. `SourceSquadsConfigurationPermissionsComplete.all_outcomes` connects
  their extracted source execution to the exact `permissions_run` result.
  The duplicate marker, owner, header, member and permission branches now
  carry their exact authoritative `Squads.validateCurrentConfiguration` result,
  including the first error.
  The earlier owner, executable, minimum length, discriminator, four zero-key
  words, 2-of-3 threshold and tag-choice checks are composed in order with their
  accepted and rejected paths through source instruction 816. The continuation
  jump, member count, distinct keys, stored-key matches and permission policy
  are now composed for every outcome through source instruction 684. This
  execution theorem composes with the creation preflight and supplies every
  live input to the downstream address validator and initializer.
  `SourceCreationThroughConfiguration.body_relates` proves the complete
  authoritative creation body agrees with extracted source on every normal
  outcome and native host abort. `SourceCreationParsedTerminal.public_relates`
  composes this with public parsing for valid serialized eight-account creation
  input, deriving the exact public result or a genuine native trap.
  `SourceCreationAllSerialized.all_outcomes` additionally covers wrong account
  count, duplicate slots and wrong instruction length. The complete
  `SourceEntrypointComplete.all_observations` composes all serialized public
  opcodes, including empty and unknown instructions and every withdrawal path,
  for arbitrary compiler observation parameters. Its `successful` theorem
  removes the native-trap alternative for every successful public handler run.
  `SourceAuthenticInput` applies these theorems to the SDK transaction serializer
  at the authentic sBPF entry stack pointer and derives layout validity from
  bounded transaction inputs. `SourceLinkedCpiInput` does the same for the SDK's
  linked-CPI serializer. It additionally proves the exact reached frame,
  base runtime fields, all 95 ordinary entry memory accesses and all 13
  writeAccountInfo helper accesses for bounded account data. Later reached
  theorems discharge the remaining 19 helper accesses. Syscall conditions and
  whole-program machine composition remain open. The linked-CPI serializer is a model, not an Agave bytecode
  correspondence theorem.
  `MachineLinkedAccessFrontier3.reached_access_or_remaining` proves every
  reached ordinary statement is safe unless it lies in one of the two key
  helpers. A kernel check counts their 16 ordinary memory sites. The exact
  reached cursor call provenance is now proved by `MachineCursorChainCalls`,
  `MachineCursorLoopCall` and `MachineCursorCallRegions`: every fixed-chain
  helper return supplies the next canonical slot, and all reached cursor
  arguments are authenticated 88-byte account regions. `MachineCursorPersistence`
  carries the region through helper execution, and `MachineLinkedCursorAccess`
  discharges both actual cursor-helper loads for bounded linked-CPI input.
  The two generic continuation loop calls are unreachable. A kernel check
  counts all 14 static cursor calls, including those two unreachable sites.
  `MachineKeyHelperPersistence` proves that authenticated 32-byte pointer
  regions survive all internal `pubkeyEq` and `pubkeyCopy` helper steps and
  suffice for their ordinary access safety. `MachineKeyCalls.all` discharges
  its `CallRegions` premise at every reached entry call.
  `MachineKeyProgramRegion` proves the original serialized program ID's
  32-byte region at every reached helper call passing register 212.
  `MachineKeySlotRegion` proves no-wrap and spill separation for bounded
  slot-relative key windows and caller-workspace key windows.
  `MachineKeyCopyDestination` proves all four account-key copy destination
  arguments are fixed windows in the canonical first serialized account.
  `MachineKeySourceCertificate`, `MachineKeySourceReach`,
  `MachineKeySourceSites`, and `MachineKeyCopySource` prove the corresponding
  four source arguments derive from authenticated account slots through the
  actual optimized CFG and reached call sites. `MachineKeyCallInventory`
  checks that the only other key-copy argument pair is the caller workspace
  and original program ID. `MachineKeyWorkspaceReach` proves that workspace
  pointer survives the optimized control flow from its stack-address
  definition to the reached call. `MachineKeyCopyRegions.reached_parameters`
  proves both initialized helper parameters have complete 32-byte regions
  at every reached key-copy call.
  The same inventory kernel-checks all 25 key-comparison calls and their
  argument pairs. `MachineKeyEqCoreRegions` proves both pointer regions at
  the three member-key pair comparisons. `MachineKeyEqDirectRegion` proves
  both pointer regions at five additional comparisons using authenticated
  account slots, the first account key and the serialized program ID.
  `MachineKeyEqStackRegions` proves both pointer regions at three more
  comparisons using two kernel-checked stack-address dataflow certificates.
  `MachineKeyEq309Region` proves the two comparisons that carry an account-key
  pointer from optimized block 180 through the shared control-flow join.
  `MachineKeyEqConfigMemberRegion` proves three member-key comparisons through
  their bounded u16 configuration offset. `MachineKeyEqSysvarRegion` proves the
  sysvar key comparison, and `MachineKeyEqConfigPolicyRegion` proves three
  configuration-policy comparisons. `MachineEarlyProgramPointerReach` proves
  the original program-ID pointer through the early parser, and
  `MachineKeyEqEarlyRegion` proves the `[82,61]` comparison.
  `MachineKeyEqAllRegions.reached_regions` covers every one of the 25 reached
  comparison calls and `reached_parameters` transports both regions to the
  helper frame. `MachineLinkedAccessComplete.reached_access` proves all reached
  ordinary entry/helper memory sites spill-disjoint under bounded authentic
  linked-CPI input. `MachineLinkedRuntimeBase.of_host` shows that only the
  reached syscall host-frame field remains for SDK runtime admissibility.
  `MachineLinkedPdaHost.reached_frame` proves all three PDA host frames under
  bounded authentic serialized transactions. `MachineLinkedHostFrontier.reached_or_remaining`
  now proves both Rent sites and all three PDA sites, leaving two native CPIs.
  `MachineLinkedRuntimeFrontier.of_remaining` composes those two CPI host frames
  into the full runtime admissibility contract once proved.
  `MachineAuthenticHost.default_native_host` proves the top-level default
  SDK input starts with the native CPI host configuration. `MachineNativeMeta`
  proves Rent, PDA and native CPI transitions preserve it, kernel-checks all
  helpers are syscall-free, and carries the property through every reached
  optimized entry/helper state. `MachineDefaultCpiFrontier.of_inner` reduces
  default-transaction runtime admissibility to the nested live CPI privilege,
  write-window and native input relation at the two CPI calls. That relation
  and source/IR memory correspondence at the CPI sites remain open.
  `MachineAuthenticHost.native_iff_default` proves the initial native CPI
  premise holds exactly when the modeled handler is the default handler and
  the linked-callee list is empty. The linked-CPI proof path therefore needs
  its own host-frame argument for installed handlers; the native System CPI
  frame theorem cannot be applied there without further restrictions.
  The three member-key pair
  shapes each occur at two sites.
  `MachineZeroWordsShape` kernel-checks the sole zeroing call, its exact
  creation-block argument vector and helper signature, including at a reached
  call site. `MachineZeroWordsConstants.reached_window` proves its live caller
  pointer is the canonical 144-byte first-account data window outside compiler
  spills, and its offset/count registers are exactly zero and 18. The helper
  frame receives those values through the actual compiled parameter binding.
  `MachineZeroWordsLoopBound` proves that each arithmetic iteration from
  offset zero and count 18 targets one of 18 spill-separated eight-byte words,
  and that advancing the offset and decrementing the count preserves this
  finite invariant. `MachineZeroWordsLoopReach` carries it through actual
  helper branches, store instructions and loop jumps.
  `MachineZeroWordsStep` checks the optimized helper's actual store-block
  register updates and branch condition. It proves the store instruction
  spill-safe when the live state satisfies that finite loop invariant.
  `MachineLinkedZeroWordsAccess` discharges the actual zeroing store for
  bounded linked-CPI input, reducing the frontier from 17 sites to 16.
- Instructions-sysvar parser, full key identities, signer-bit checks and read bounds.
- Successful serialized withdrawals imply an authenticated transaction signer is
  one of the stored original keys and the recipient equals the stored destination.
  Public-dispatch rejection and rollback without an original signer are proved,
  including after supported withdrawal/deposit/external traces. This uses the
  runtime's supplied signer set, not a local proof of Ed25519 verification.
- Whole creation ties canonical derivation to the original recipient and program
  identity, preserves the original keys through native System CPIs, initializes
  the exact field bytes and padding, frames other accounts and preserves balance
  words. Persistent genesis commit is connected to the public entrypoint and
  the general top-level trace.
- `CreateSuccess.public_create_from_serialized` constructs real public-entrypoint
  creation from original serialized inputs, preflight/rent/Squads conditions and
  canonical/runtime input facts. It derives parsing, both native System CPIs and
  final initialization without assuming successful intermediate executions or
  desired postconditions.
- `CreationWitness.public_creation_succeeds` inhabits those input conditions using
  a concrete account database, actual transaction serialization, three distinct
  on-curve test keys, an eligible existing Squads account, and canonical Squads,
  custody and Vault addresses. Kernel checks validate the finite input constants;
  the actual handler success uses the universal constructive theorem. External
  Squads account provenance and signature verification retain their stated boundary.
- `CreateCommit.public_creation_commit` derives persistent created fields from
  real public execution and commit. `CreationTrace` starts the supported trace
  model from any eligible creation and preserves fields, original authorization,
  positive account retention and exact accounting. The concrete
  `CreationTraceWitness.creation_then_partial_trace` follows actual creation
  with an actual authorized partial withdrawal. `WithdrawalLifecycleWitness`
  continues through full withdrawal, proves the committed balance equals the
  1,893,120-lamport storage reserve, and proves an unsigned public request
  rolls back the complete persistent state.
- `GeneralVaultTrace` admits every top-level same-program invocation within
  serialization bounds: arbitrary account lists, duplicates, writable flags,
  instruction bytes and errors. Preservation follows from actual execution and
  commit; external ownership rules apply only to other-program edges.
  `GeneralCreationTrace` connects eligible actual creation to those traces,
  preserves every initialized field and positive balance, and binds later
  successful withdrawals to the original keys and recipient. Accounting uses
  observed debit/credit; the withdrawal theorem separately proves the exact
  requested amount. The tracked account already exists; no claim is made that
  unrelated absent writable accounts cannot be materialized by the SDK model.
- Actual extracted-source correspondence covers retained reserve, account cursor
  navigation, recursive account traversal, pubkey copying and the empty-input
  path. `SourceWithdrawalComplete.correspondence` now connects every serialized
  opcode-1 request to actual extracted execution and output representation:
  arbitrary account count, instruction length, authorization, Rent policy and
  amount. Its premises are input representation, serialized layout, opcode and
  workspace geometry, with no supplied success or halting outcome.
  `SourceUnknownOpcode` covers every unknown nonempty opcode.
  `SourceInitializationTail` covers all return-code and owner/size outcomes of
  the actual post-Assign creation suffix; `SourceCreationCount` covers every
  wrong creation-account count. `SourceInitializationSeeds`,
  `SourceInitializationPda`, `SourceInitializationGuards` and
  `SourceInitializationModel` now connect the actual seed writes, PDA syscall,
  canonical-key guards and signed descriptors to Allocate.
  `SourceAllocationSystem` checks the real System key guard;
  `SourceAllocationWire` proves the exact source Allocate marshalling and
  preserved continuation values. `SourceAllocationCall` covers the actual
  Allocate syscall's normal/abort transitions and return-code guards.
  `SourceAssignmentSystem`, `SourceAssignmentWire`, and `SourceAssignmentCall`
  cover the second System-key check, exact Assign marshalling, and normal/abort
  native call transitions. The remaining
  Allocate/Assign continuation and earlier creation prefix, plus final
  machine/artifact composition remain open; the separate Rent abort lemma keeps
  abort distinct from normal return.
- Checked inbound-call leaves connect the installed syscall to the real Vault
  handler and writable-account commit: exact debit/credit, positive reserve,
  fixed recipient, ordinary original-key transaction authentication, and
  complete failure rollback. `InboundVmCommit` composes the restricted repeated
  CPI trace with one real final commit, and `InboundSiteAuthorization` binds
  original-key authorization and fixed destination to the installed handler.
  `InboundVmAuthorization` carries those original stored keys and destination
  through the restricted trace to the next successful withdrawal.
  `InboundAgaveBoundary` hand-formalizes separate authoritative account
  synchronization and final header validation across the restricted same-VM
  trace, without assuming intermediate raw-header coherence. Rust-to-Lean
  runtime correspondence, caller-buffer provenance, feature activation and
  arbitrary caller continuation remain open.
- Rent arithmetic, authentic syscall adapter and account-memory framing.
- Local runtime suite: 19 fixture/property tests plus one real-Squads integration test passed
  on Vault ELF SHA256
  `49fe8f6977bfbb1fae6d865c9ad295cfdfb3faa347a46d8d9550b634ba37c2a8`.
  The unit tests use synthetic Squads multisig fixtures. The separate integration
  test executes actual Squads multisig creation, prior configuration activity,
  two-vote approval/execution, Vault creation and partial/full withdrawals, then
  actual Squads-controlled System spending from custody. Signature verification
  stays enabled; only Squads' global ProgramConfig is a local genesis fixture.
  No synthetic multisig is installed in that integration test.
- The fixture suite includes 768 deterministic randomized transactions combining
  deposits, partial/full withdrawals and rejected requests, checking exact native
  SOL accounting and unchanged custody state after every step.
- The extended fuzz campaign passed 1,360,128 generated transactions across 64
  seeds: 365,393 expected successes and 994,735 expected rejections. Exactly
  1,307,667 transactions invoked Vault; the rest were native deposits with checked
  custody invariants. All 320 unique campaign/seed pairs completed, with exact
  artifact/input hashes unchanged. The [report](audits/fuzz-2026-12-14/report.json)
  and [log](audits/fuzz-2026-12-14/run.log) preserve the evidence. These are
  randomized/systematic property tests, not coverage-guided fuzzing.
- The integration Squads ELF was built from clean pinned source
  `3a39735d0c56249bf2ce4b16b3229d7be87ad55f`, default production features
  (`custom-heap`, `default`; no `testing`), with cargo-build-sbf 4.1.0 and
  platform-tools 1.54. Its SHA256 is
  `26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769`.
  This does not claim equivalence with the currently deployed mainnet binary.
- Rust checks run with `RUSTFLAGS=-Dwarnings`; formatting check passes.

## Strict artifact certification

The main `VaultV1.entrypoint` now passes `--certify --certify-strict`, including
source translation, lowering, optimization, IR-to-ELF refinement and ELF checks.
It uses one 448-byte explicit workspace with disjoint regions and six infallible
outlined helpers. The compiler reports 1295 instructions, 568-byte machine frame,
zero heap allocation and no unverified peephole transformations.

Current strict ELF SHA256:
`49fe8f6977bfbb1fae6d865c9ad295cfdfb3faa347a46d8d9550b634ba37c2a8`.
Certificate SHA256:
`f172d6ad833ebbdc2e6f1e97d389c95595ce039dd93cfa7a1429bea43c209b38`.

The external SDK uses base revision
`45d738cfaafb16bf3f74604a7d660484d5b3a554` plus the reviewed proof extension in
`toolchain/lean-svm-cursor.patch`. `toolchain/lean-svm.json` pins that patch and
all four changed/new source files. `scripts/check-toolchain.py` rejects a
revision, patch, source hash or changed-file-list mismatch. The original SDK
checkout remains pristine; no SDK clone is stored in this project.

The extension proves Rent, PDA and CPI allocation-cursor independence at identical
memory. It adds an exact-memory syscall rule whose whole-program validator still
requires `checkNoScratch`. The generic arbitrary-private-memory CPI gate remains
closed; its negative regression and the SDK counterexample remain checked.
Only certificate-construction traversal fuel increases from 512 to 4096; Lean proof
limits and independent validation are not disabled or increased.

`ArtifactFrontier.reachable_frontier` now discharges allocation-frontier readiness
for every input over the actual extracted program and replay certificate, with no
frontier premise. Literal reification is followed by kernel-checked syntax and
small-step proofs. It does not prove Lean-handler-to-Mono correspondence or
all reached machine memory accesses. `ArtifactMachine` separately kernel-checks
the actual entry frame (448-byte source workspace, 568-byte total, 44 spills)
and all six zero-spill helpers with no calls or syscalls. `MachineFrameGeometry`
proves the exact private interval and workspace/account separation;
`MachineRentSite` proves relational Rent framing at the actual workspace, with
constructive syscall success. These leaves do not establish full
`MachineAdmissible` or final loaded-image execution. `MachineReach` now derives
frame admissibility at every actual optimized-IR location, including the
depth-one helper bound and entry-only syscall execution. `MachineRuntimeFrame`
derives the complete runtime frame field from explicit initial stack bounds
and exact private-region identity. It also kernel-checks that the actual
optimized read-only pool is empty, discharging its runtime mirror field, and
proves runtime account-region visibility from the initial stack bound.
The authentic `0x200001000` entry stack pointer satisfies all required stack,
account-separation and alignment bounds by a separate kernel check.
`MachineSdkInput` constructs an SDK serialized source state with that authentic
stack pointer, preserves `ValidSerializedInput`, proves exact `InputRep`, and
specializes the full reached runtime frame field. Its `runtime_base` theorem
discharges every nonrecursive SDK runtime-admissibility field for an input at
`ACC_MEM_LO`; reached ordinary memory and host calls remain. It does not assert Agave
whole-buffer identity.
Individual memory
accesses and syscall argument/descriptor invariants still need composition.
`MachineSyscallInventory` kernel-checks all seven actual optimized-IR syscall
sites and proves that every operationally reached syscall belongs to that
inventory. The only reachable syscall families are Rent, PDA derivation and
CPI; this site classification does not itself prove argument values safe.
It also proves that each reached Rent call uses virtual register 2. A separate
kernel check establishes that register 2 has one definition, the first entry
statement `stackAddr 2 (-448)`, and is absent from every block-parameter list.
`MachineRentReach` now proves the operational register-value invariant at every
reached Rent site and instantiates `MachineRentSite.spill_frame` with its exact
runtime argument tuple. The proof follows full statement execution, syscalls,
helper returns and block jumps; there is no supplied pointer-value premise.
`InboundVmTrace` now proves cumulative debit/credit and immutable Vault data
across arbitrarily many actual successful withdrawal or rejected CPI syscalls
within one installed VM, under explicit stable caller geometry. The Agave
adapter above supplies a restricted final-deserialization model, with the
external correspondence boundary stated. `CompilerCpiRuntime` and
`CompilerSystemFrame` prove the
native syscall rejection branches and protected memory behavior under their
stated runtime input relations; `CompilerCpiSpillFrame` further derives the
private-memory contract from those relations. Their reached-site composition
remains open. `MachineCpiReach.reached_outer` proves the outer instruction and
singleton AccountInfo read spans at both reached native CPI calls directly
from their live argument registers and workspace geometry. Its live-frame
theorem reduces the remaining host proof to the nested privilege and write
windows, native input relation, and live host provenance. `MachineNativeMeta`
discharges live host provenance for the default top-level SDK transaction.
`MachineCpiReach.reached_instruction_account_count_any` proves the optimized
instruction header declares exactly one account at every reached native CPI.
`MachineCpiInstructionDataLength.reached_any` proves its payload length is
either 12 or 36 bytes, matching the Allocate and Assign encodings; these
theorems do not yet preserve the pointed-to contents across the preceding
helper calls. `MachineCpiInstructionPointers.reached_any` now proves that
the live instruction record points to the exact workspace meta and data
buffers at `stackSp - 128` and `stackSp - 56`.
`MachineWriteInfoExecution` additionally checks the exact optimized
`writeAccountInfo` helper against the compiled helper list and proves that
every successful execution produces the source helper's exact memory image,
with unchanged host metadata. Its reached-call theorem supplies the live
workspace and authenticated account pointers from operational reachability.
It also proves that the helper preserves both signer-group header words.
`MachinePubkeyCopyExecution` checks and executes the exact optimized pubkey
copy helper, including overlapping source/destination behavior, and proves
the reached workspace copy preserves the same header words.
`MachineCpiSignerGroupCount.reached_any` composes those helper frames with
operational reachability and the intervening stack writes to prove that every
reached native CPI sees exactly three seed descriptors in its signer group.
`MachineCpiSignerGroupPointer.reached_any` proves the adjacent signer-group
pointer targets the live `stackSp - 256` descriptor buffer at every reached
native CPI, again through both helper returns and intervening stack writes.
`MachineCpiGroupsReach.reached_of_slices` composes those live header words
with the workspace geometry, reducing nested signer-group visibility to the
three seed descriptors and their referenced byte slices.
Its descriptor-word theorem states that obligation as six exact live memory
words; those values still need to be transported through the full machine
trace and the preceding PDA/native CPI host effects.
`MachineCpiDescriptorHelperFrame.reached_write_info` and
`reached_copy_key` prove that the two actual compiled marshalling helpers
preserve all 48 descriptor bytes at their reached calls, including helper
source/destination aliasing. `MachineCpiDescriptorHelperFrame.upper_store`
proves the later upper-workspace writes are disjoint from all descriptor bytes.
Its two `reached_upper_store` lemmas lift that byte frame to the actual
optimized IR store and immediate-store semantics.
`MachineCpiRouteCertificate` kernel-checks the incoming edges to creation
blocks 304, 305, 306 and 311, and inventories both native CPI call sites.
It now checks the exact ordinary/helper/native-call segmentation of both CPI
blocks. `MachineCpiDescriptorHelperFrame.ordinary_statements_of_check`
proves that every certified ordinary segment preserves the full descriptor
table; `MachineCpiBlockExecution.allocate_helper_tail_frame` composes the
reached optimized account-info helper with the actual Allocate tail stores.
`MachineCpiBlockExecution.ordinary_prefix_run_reach_frame` carries the table
and operational reachability through an executed ordinary prefix without
requiring a later CPI to return. Its Allocate and Assign specializations now
reach the actual first helper in each compiled block. Both optimized
account-info helper tails and the Assign key-copy/middle segment have local
descriptor frames with the exact remaining compiled instruction suffix.
`MachineCpiBlockExecution.allocate_info_reaches_cpi` and
`assign_info_reaches_cpi` now carry operational reachability and descriptor
bytes from each actual helper through the ordinary instruction tail to its
native CPI, without assuming the CPI outcome. `assign_copy_reaches_info`
connects the two Assign helpers through their actual middle stores.
`MachineCpiBlockExecution.reached_allocate_return_frame` composes the actual
reached first-CPI argument tuple with the native runtime descriptor frame.
It explicitly requires identification of reached IR memory and metadata with
the source-built Allocate image; proving that identification remains the
next central machine/source correspondence obligation.
`MachineCpiDescriptorNative.allocation_inputs` establishes a second native
input geometry for the actual source-built Allocate image, with the descriptor
table protected; `allocation_call_preserves` proves the runtime syscall leaves
those 48 bytes intact on every returning result code. Reached optimized
machine-state correspondence to that source-built image remains open.
`MachinePdaDescriptorCarry.vault_prefix_descriptors_preserved` now proves the
Vault PDA host effect preserves the first four descriptor words before either
native CPI, including a failed bump search; the final two descriptor words
are written after the PDA call.
The source-site
frame theorem is still conditional on reached IR/source memory and metadata
equality; that state correspondence remains open.
`MachineCpiVisibility` proves the relevant word, byte, key,
instruction and account-info buffers are visible outside the actual spill
interval when they meet its explicit workspace/account bounds.
`MachineCpiSource` derives actual Allocate/Assign marshalling, seed visibility,
System key, 144-byte Assign length and serialized native-host premises from
real preparation and the previous native Allocate result. Reached IR state
correspondence remains to be composed with those local CPI contracts.
`MachinePdaCpiArgs` now derives the actual reached CPI tuple and the PDA
workspace pointers/counts through a kernel-checked register certificate and
operational reachability. `MachineProgramPointerReach` now proves the Vault
PDA program-key register 212 is the original serialized program-ID pointer at
every reached call/syscall use. `MachineProgramKeyGeometry` derives its
account-region bounds from `ValidSerializedInput` and proves program-key byte
visibility for all three reached PDA calls. `MachinePdaDescriptors` proves
all descriptor words lie in the actual 448-byte workspace and composes them
with the reached PDA host frame. The referenced seed-byte visibility remains
an explicit premise requiring live pointer provenance.
`MachinePdaLastStores.reached_last_length` proves from actual optimized
reachability that each of the three PDA calls sees its final seed descriptor
length written immediately before the syscall (32, 1 and 32 bytes). The
`MachinePdaPointerWrites` proves each final seed descriptor pointer equals
the live register written immediately before that length. The register and
slot certificates in `MachinePdaPointerRegisters`, together with
`MachinePdaCustodyFinalSeed` and `MachinePdaFinalSeedVisibility`, prove the
final seed byte window at all three PDA calls lies outside compiler spill
memory: multisig account data, the custody-index workspace byte, and the
recipient account key. `MachinePdaDescriptorCarry` proves the first Squads
PDA syscall preserves its entire 48-byte descriptor table, including every
eight-byte word, despite writing its separate output and bump locations.
`MachinePdaLocalLengths` follows actual optimized statement prefixes with a
sound eight-byte stack-memory transfer rule and kernel-checks six earlier
descriptor lengths: both initial Squads seeds, the three newly written custody
seeds, and the Vault namespace. Its reached-site theorem yields their exact
live values at the PDA host calls.
`MachinePdaLocalRegisters` proves from the optimized local register transfer
that the initial Squads namespace register is `stackPtr - 392` and the Vault
namespace register is `stackPtr - 264` at their PDA calls. It also checks the
corresponding register facts at the earlier descriptor-store sites.
`MachinePdaLocalPointerWords` combines those register facts with actual
eight-byte stack stores and a sound pointer-word transfer rule. Its checked
reached-site theorems prove both initial Squads pointer words and the Vault
namespace pointer word hold the expected live stack addresses.
`MachinePdaCrossBlockPointerWord` extends the checked register dataflow with
register 497 across the first Squads PDA and proves the custody prefix pointer
word at the second PDA call is `stackPtr - 384`. This uses the actual store in
the second PDA block and retains arbitrary normal return values from the
earlier host call.
`MachineScalarCertificate`, `MachineScalarSites` and
`MachinePdaPointerRegisters` now also carry the custody multisig-key pointer
relation across the parser helper: register 520 equals the authenticated
multisig-data pointer plus eight bytes at the second PDA call.
`MachinePdaCustodyKeyWord` follows the actual second PDA block and proves the
descriptor word written from that register has the same value in live IR
memory at the syscall.
`MachinePdaDescriptorAfterFirst` composes the reached first-call argument,
namespace pointer and namespace length certificates with the modeled PDA
syscall frame. For every normal return code, its post-memory still contains
both exact namespace descriptor words.
`MachinePdaInterveningBlocks` proves the two blocks between the PDA calls
preserve all memory, including the read-only parser helper call.
`MachinePdaSecondPrefixFrame` proves all six stores before the second PDA
syscall preserve both namespace descriptor words. `MachinePdaRouteCertificate`
kernel-checks the only incoming edges to the intervening blocks and locates
the second PDA syscall. `MachinePdaRouteExecution` composes their actual
execution and proves both original namespace descriptor words at every
reached second PDA syscall. All PDA descriptor pointer and length values now
have reached optimized-program proofs. `MachinePdaNamespaceVisibility` closes
all referenced seed windows of all three reached PDA calls directly from live
IR memory, including the custody multisig key, label and index. It derives
the three PDA host frames without a source/IR memory equality premise.
Whole-program source/runtime correspondence remains open.
`MachineVaultPdaSeedSource` proves the source Vault-PDA descriptors reference
only the namespace workspace and authenticated recipient key. It transfers
that result into the reached host frame under an explicit source/IR memory
equality premise, which still needs a whole-program correspondence proof.
`MachineSquadsPdaSeedSource` proves the source three-seed multisig and
four-seed custody PDA references lie in workspace or authenticated account
memory under explicit account bounds, including the updated descriptors after
the first PDA result. It transfers those byte-visibility facts to live IR memory
and host frames under the same explicit source/IR correspondence premise.
`MachinePdaHost` derives the output and bump-byte geometry for every reached
PDA call and instantiates the runtime host frame theorem without assuming a
successful PDA result. Its lower-level theorem retains explicit descriptor,
seed-byte and program-key premises; the later reached theorems discharge the
descriptor and program-key premises as described above.
`MachineStackAccess` kernel-checks every optimized source stack access and
proves that all 55 reached stack loads/stores stay in the 448-byte workspace,
disjoint from the actual compiler spill interval. `MachineEntryAccess` now
discharges all 95 entry ordinary-memory sites from authenticated account bounds,
the actual cursor loop, and the guarded account count. The 32 helper sites include
13 writeAccountInfo sites discharged by `MachineWriteInfoHelper`, two
cursor sites by `MachineLinkedCursorAccess`, one zeroWords site and 16 key
helper sites. All are discharged by `MachineLinkedAccessComplete`. These counts are checked
against the actual optimized program in Lean's kernel. There are no
`rodataLoad` statements in this optimized entry program. `MachineDynamicAccess`
shows that account-region bounds suffice for ordinary loads/stores but does not
prove those bounds. The six helpers have 32 additional ordinary memory sites;
some access the caller's source workspace. Their workspace/account provenance
is now proved; syscall conditions remain for full machine admissibility.
`MachineHelperBounds` kernel-checks all six helper bodies, including the exact
count of 32 ordinary memory sites, and proves they use bounded argument or
workspace buffers. The helpers
have no source-stack or rodata memory operations. Its reached-site theorem
reduces all 32 sites to visibility and nonwrap of the live base-register buffers;
its region theorem reduces these premises to authenticated account memory or
the 448-byte source workspace. That classification now follows from every
reached key helper call. `MachineHelperCallRegister` proves that both
reached writeAccountInfo calls receive the exact `stackSp - 112` workspace
output pointer. `MachineFirstAccountSuffix` now proves the other live call
argument is the original authenticated first-account pointer and classifies
both arguments as account/workspace regions under the serialized base bound;
callee parameter transport is composed for writeAccountInfo below.
`MachineWriteInfoHelper` now transports both call arguments through every
actual writeAccountInfo helper state and proves its 13 ordinary loads/stores
avoid compiler spills under the authentic input-base and stack bounds.
`MachineCursorChain` additionally proves the actual helper-chain register
updates, original parser memory and guarded account counts, setting up those
later access proofs without assuming cursor values.
`SourceInitializationComplete` now relates every outcome of the complete
`initializeVaultAt` body to the extracted code, including PDA derivation,
Allocate, Assign and permanent writes. `SourceCreationThroughConfiguration`
composes the creation preflight and Squads configuration source through the
initializer with exact authoritative results, preserving normal returns and
native traps. `SourceCreationParsedTerminal.public_relates` covers the valid
serialized eight-account public creation path. `SourceCreationAllSerialized`
and `SourceEntrypointComplete` compose all public serialized opcode paths,
with native host traps explicit.
`SourceCreationLength` and `SourceCreationDuplicate` cover bad
instruction length and duplicate slot rejection, while `SourceCreationParser`
derives the live parsed values up to the first policy check for a valid
serialized creation input. `SourceCreationFront` and its rejection companion
cover the first writable, signer and distinct-key preflight branches. `SourceCreationFrontStep` and
`SourceInstructionsKeyStep` now compose accepted continuations and exact
rejections through Instructions-sysvar identity without a success premise.
`SourceInstructionsBounds` and its rejection companion now check those seven
malformed length, table and meta paths individually; their exhaustive source
step is checked by `SourceInstructionsBoundsStep`. `SourceInstructionsComplete`
now composes the actual requireThreeTransactionSigners source and extracted
code for every result, including program ID and original three signer-meta
checks.
`SourceCreationAccountStep` now covers all eight System/account guard outcomes
and reaches the actual Rent node on success. `SourceCreationRentStep` composes
all actual Rent policy and funding outcomes, including the exact reserve
calculation and insufficient-funds rejection.
`MachineCursorHelper` checks the actual optimized next-cursor helper's
successful symbolic execution against valid serialized input. The inbound
caller trace now includes guarded foreign operations, nested Vault calls,
arbitrary grouping and enclosing abort rollback; correspondence of arbitrary
Agave bytecode and syscall execution to that operation abstraction remains
external.
`AgaveWithdrawalBoundary` packages actual entrypoint all-outcome withdrawal
effects with authoritative field/data snapshots and signer provenance. It does
not assert whole-buffer equality with the SDK serializer: pinned Agave writes
`rent_epoch = u64::MAX` at each nonduplicate account tail, whereas that SDK
field is zero. These bytes are not read by Vault.
Remaining obligations are
described in the
[independent compiler review](audits/compiler-boundary-review-2026-12-14.md).
The earlier
13,736-byte compatibility artifact is superseded; it was not source-certified.

## Remaining proof and integration gates

1. Compose inbound CPI with the checked general top-level trace across creation,
   deposits, repeated withdrawals and unrelated transactions. A
   serialized-input layout theorem alone does not establish authentication or
   reachable account ownership.
2. Runtime signer authenticity, crypto/syscall and deployment facts collected
   as explicit external assumptions; no desired Vault invariant as an assumption.
3. Prove that authentic native creation hosts cannot take the source theorem's
   trap branch, establish machine admissibility for every syscall (the full
   reached ordinary-memory access and runtime frame fields are now proved
   from initial stack bounds), and compose these with the exact
   artifact refinement. The allocation-frontier
   obligation is now discharged; strict CLI acceptance does not close these others.
   The SDK-side input adapter now sets the authentic entry stack pointer
   (`0x200001000`) while preserving the serialized account layout. The SDK's
   convenient `serializeTx` source state starts at `0x300000000`, which does not
   satisfy the reached helper-frame upper bound. Its correspondence to pinned
   Agave field layouts remains a separate runtime boundary.
4. Repeated review of the completed proof and artifact chain, plus verification of
   the production Squads dependency. Local actual-program integration is covered;
   deployed binary equivalence and upgrade-authority state are not established.
5. Release/deployment immutability verification. No deployment has been performed.

The independent review is in `audits/independent-review-2026-12-14.md`.
Source warning cleanliness and proof completeness are separate gates; neither
implies the other.

## Commands

Add the installed Lean 4.36.0 `bin` directory to PATH, then run from `vault-v1/`:

```
./scripts/verify.sh source
SQUADS_V4_ELF=/path/to/pinned-squads.so ./scripts/verify.sh runtime
python3 scripts/fuzz.py
SQUADS_V4_ELF=/path/to/pinned-squads.so ./scripts/verify.sh release
```

The [fuzz-testing guide](FUZZING.md) documents the large compiled-contract
campaign, its exact oracles, reproducible seeds and scope. The completed run's
evidence is linked above.

The release command intentionally fails until the named
remaining protocol gates are actually closed. It never substitutes compatibility
certification. `VAULT_V1_ELF` selects the exact ELF for runtime tests. The default
is `build/vault-v1.so`. `SQUADS_V4_ELF` is required for runtime checks and must name
an existing pinned-source production-feature Squads artifact; absence is a failure,
never a silently skipped test. The tested artifact is currently at
`/tmp/vault-squads-review.IZOEC1/artifacts/squads_multisig_program.so`; its exact build
command, feature fingerprint, source/lockfile provenance and test sequence are
recorded in the independent review. Cargo builds outside the project. Rust dependencies are
locked. The Lake manifest records the external lean-svm path; update that local
path if moving the checkout while preserving the exact revision.
