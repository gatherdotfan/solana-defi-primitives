# Solo Loan V1 correspondence review

Base 9d5810dac74c035a96af8f2e2b7c798fc778ab57. Reviewed SPEC, VERIFICATION, AUDIT and AUDIT-FOLLOWUP against program/src/lib.rs and spec-lean/SoloLoan.lean. **M** means an explicit Step guard or effect. **E** means a supplied Input fact or Attempt readiness premise. **O** means outside the abstraction. Prior independent compiled tests and the 31 model proofs did not compare individual executions.

## Transition map

| Wire and Rust path | M | E and O |
|---|---|---|
| 0 enter / create | fresh to posted, signed borrower and sponsor, positive P,C,R,T, future deadline, restriction differs from B, fee fits with P, sponsor pays rent and B locks C | E eligibility, actual missing rent, feasible balances. O System allocation and assignment, prefunded PDA mechanics |
| 1 exit / cancel | posted, B signs before D, C to B, cancelled | E recipient usable |
| 2 exit / expire | posted at or after D, permissionless C to B, expired | E recipient usable |
| 3 enter / fund | posted before D, signed distinct eligible lender matching restriction, P to B and ceil(P/100) to revenue, active with lender and M = now + duration below 2^63 | E matchesTerms and eligible, treasury identity, sufficient funds. O activation field |
| 4 exit / repay | active before M, signed payer distinct from lender, unfrozen correct owner, exact R to lender and C to B, repaid | E token state, source authority, collateral deliverability |
| 4 flag 1 / fallback | same time and payer rules, USDC and wrongOwner and unfrozen, R locked as pending and C returned, repaid | E actual ATA owner and freeze facts. O creation and derivation of H |
| 5 exit / seize | active at or after M, C to lender, defaulted | E destination usable |
| 6 maintenance / sweep | initialized, positive excess only to recovery. SOL protects reserve, refund and SOL pledge. USDC protects pledge or pending by selector | E balances and reserve. O storage of unsolicited deposits |
| 7 maintenance / refund | terminal, positive refund to sponsor once, cleared | E lamports and destination |
| 8 maintenance / close | initialized, empty, zero due for selected custody, min(proceeds,rent) to sponsor and rest to state | E actual existence, closability and proceeds. O destruction and recreation |
| 9 maintenance / deliver | repaid, positive pending, restored unfrozen lender, full pending to lender once | E ATA exists and is funded |

All four settlement paths use finish. M refund = min(paid, rentDrop). E rentDrop is the saturating difference of live and receipt minimums. M move lists constrain destinations and gross amounts even for identical assets. M Attempt failures preserve state and emit no moves. E external failure can reject a valid Step. O error precedence, CPI implementation, Solana atomic rollback, fees and instruction scheduling.

## Projection and discrepancies

- M terms map B (16), F (192 live or 96 receipt), optional lender (160), P/C/R (88/96/104), asset bytes 10/11, D/T (112/120). M status 9 maps 0..5 to posted through defaulted. Fresh is absence of initialized state. N at 48 and M at 136 map to lender and maturity. Live top-up 144 maps to paid. Receipt 128 and 136 map to refund and pending. Live obligations start at zero.
- O magic, version, reserved bytes, bump, PDA seeds and ID 80, activation 128 and terminal timestamp 88. O shrink from 224 to 144. Lean retains terms, paid and maturity as history even when Rust discards them. M no reset follows from terminal stability. O permanent physical retention.
- M wallet keys denote identities. E eligibleParty collapses wallet curve, System custody, treasury exclusions and indexed Squads authorization. O account order, alias rules, privilege merging, program addresses, owner and data validation, mint, delegate and ATA checks. The Lean signature bit cannot establish who signed without the input adapter. The Rust create restriction also excludes treasury keys. Lean only excludes B explicitly.
- M fee uses unbounded (P+99)/100. Rust uses checked total and division without the intermediate addition. E wire ranges, balance sufficiency, checked destination sums and rent changes. O malformed wire, injected state corruption and exact rejection codes. Lean permits unrepresentable inputs and impossible combinations of environment flags. Set wrongOwner and frozen only for relevant token legs.
- M rent and SOL pledge share L physically. USDC pledge and pending use distinct ATA(L) and ATA(H). tokenRent is the selected ATA's lamports. Revenue and recovery are separate wallet or ATA balances. O no persistent ledger or ATA existence bit in Lean. In particular close may repeat abstractly without a failed existence premise. A fallback can remain locked indefinitely. No model liveness guarantee.

## Executable comparison

[Reference.lean](spec-lean/Reference.lean) imports the unchanged model. For every operation, evaluate_iff proves that a returned pair is equivalent to Step. accept_iff adds the readiness bit. reject_iff proves that none is equivalent to the exact failure premise of Attempt. attempt_correct proves membership of the returned state and moves in Attempt, using the old state and empty effects on failure. The success bit is essential because a successful operation can leave state fields unchanged. These proofs do not cover the line protocol, test adapter, compiler or machine code.

[The driver](tests/tests/support/differential.rs) uses one Lean process. The first request of each independent trace initializes a fresh offer with the scenario terms. Lean threads its own state through later calls. Before submitting each Loan transaction the driver takes the following steps.

1. Choose the actor, tag, terms and time, and build the transaction. Keys 1 through 4 denote borrower, lender, sponsor and third party. All are eligible fixture wallets. The restriction is none or key 2. Stale input deliberately changes the principal in the funding request. Signer flags come from the metas. The actor is selected by the scenario. The signature and stale-term guards remain in Step.
2. Read current rent, balances and lender token state. Setup, donations, authority changes, freezing and thawing are external successful transactions between comparisons. LiteSVM supplies an injected initialized mint and test clock. The differential campaign has no injected Loan data and uses no Squads mock. Separate runtime tests inject malformed state and a mocked Squads configuration.
3. Set readiness false only for an incorrect refund destination, an absent selected custody ATA or insufficient third-party repayment balance. Every other external premise is fixed by the prepared scenario. This is a closed fixture adapter, not a feasibility checker for arbitrary user transactions. In particular it assumes sufficient funds for valid creation and funding, correct CPI targets, representable wire fields and valid ATAs except for the indicated changes. Neither transaction status nor Rust output contributes to the prediction.
4. Ask Lean for status, projected fields and move list. Apply the moves as signed deltas to an independent pre-execution snapshot. SOL slots cover four actors, L and both treasuries. Token slots cover those seven identities plus H. Two further slots track lamports on ATA(L) and ATA(H). All values are integer base units. Pledge SOL and rent share a physical slot. The separate transaction fee payer has no contractual role. Account preparation costs and donations enter the next starting snapshot. Movement checks observe net effects per account, so indistinguishable internal CPI orders are outside this test.
5. Submit to the compiled ELF. Compare success, balances, complete Loan bytes, program ownership and closed account absence. Compare immutable terms in Lean even after shrink. The byte projection uses scenario ID and derived bump, records activation and terminal times from predicted successful actions, and drops discarded history. For rejection the shared runner additionally compares entire writable account snapshots including absence. It compares boolean rejection, without inferring which guard failed. Exact error codes remain in the independent local-validator gate.

## Reproduction and coverage

From solo-loan with Rustup Cargo on PATH and the pinned tools in VERIFICATION.md, run the full gate. The validator requires loopback sockets.

```sh
LAKE=lake bash scripts/verify.sh
```

To repeat the comparison alone after the full build, select either pinned fixture.

```sh
export LOAN_TOKEN="$PWD/artifacts/token-fixtures/spl_token-3.5.0.so"
LAKE=lake cargo test --locked --manifest-path tests/Cargo.toml --test runtime differential -- --exact --show-output
```

Seed 20261221 drives 32 generated traces with 16 random actions each plus setup. Directed traces cover the 4 × 2 × 4 asset, restriction and exit matrix, D and M at offsets −1/0/+1, positive principals 1/99/100/101, zero amounts, nonpositive durations, one second, maximum u64 principal or repayment, i64 maturity overflow and both fallback collateral types. Failure diagnostics retain only the current scenario prefix through the first failing call with its request vector, including terms, actor, time, external events and readiness. Keys vary per run. Replay uses the same semantic roles and fixed seed. No failure trace is fabricated for a passing run.

The full gate requires exactly this completed histogram per fixture. Each count advances only after all comparisons for that attempt. Columns include environmental rejections.

| Step | Accepted | Rejected |
|---|---:|---:|
| create | 70 | 198 |
| cancel | 13 | 101 |
| expire | 15 | 99 |
| fund | 39 | 180 |
| repay | 22 | 90 |
| seize | 11 | 87 |
| sweep | 8 | 68 |
| refund | 51 | 112 |
| close | 4 | 4 |
| deliver | 2 | 4 |
| fallback | 2 | 4 |

The campaign checks for concrete disagreements under controlled inputs. It cannot establish Rust-to-Lean refinement, completeness of environmental assumptions, real Squads compatibility, network deployment correctness or liveness.

## Observed results

The complete verification run passed. Each Token fixture produced 237 accepted and 947 rejected calls across 1,184 comparisons with zero disagreements. The 35 readiness exclusions per fixture comprise 32 redirected refunds, two repeat closures with absent accounts and one insufficient repayment balance. The other 912 rejections per fixture follow from the abstract rules. The two runs replay the same scenarios. Separate temporary transcript controls confirmed that omitting the histogram, reducing the completed count or reporting the differential test as ignored fails the gate.

All 17 Rust tests passed per fixture. The original 31 Lean reports and four new evaluator reports passed with only permitted Lean core dependencies. Five existing verification controls passed. The separate validator confirmed 46 distinct transactions, 34 successful and 12 rejected with the reviewed errors and matching rollback snapshots. Source and ELF hashes matched AUDIT-FOLLOWUP.md. No live network execution or production changes.
