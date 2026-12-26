# Solo Loan: design

Status: final. The program in [program](program) follows this text. It is the second version of Solo Loan, so some
files say "v2". For an introduction, read the [front page](../README.md) first.
Goal: **ultra minimal, very safe, and usable by other protocols**.
The program will be made immutable, so nothing can be added or fixed later.

## Decided by the owner

1. Coins: SOL and USDC (classic Token program, one fixed mint), always opposites.
2. A repayment goes into the loan; both sides are then paid out from the loan.
3. Anyone who can sign may borrow or lend, including other programs and Squads vaults by CPI.
4. The first one to accept an offer gets it. No named counterparty.
5. Offers stay open until their maker cancels. No expiry.
6. A late repayment works until the lender has claimed the collateral.
7. No minimum loan length.
8. Fee: 1% of the principal, rounded up, paid by the lender on top, to one fixed treasury.
9. After a repayment anyone can trigger the payouts. Only the lender can claim an unpaid loan.
10. **Every offer leaves a permanent receipt**, also a cancelled one: the loan account is never
    closed, so its address is never used twice. It shows the parties, the terms, how the loan ended
    and when.
11. The maker of an offer pays the storage deposit. What the receipt needs stays for ever; the rest
    comes back at the end, in a step of its own that is separate from both payouts. No sponsor.
12. One full repayment, by anyone.
13. A borrower or a lender can make an offer. The maker's side is locked when the offer is made.
14. USDC sent straight to a loan by mistake goes to whoever receives the USDC payout. If the loan
    ends unpaid, that is the borrower when USDC was borrowed, and the lender when SOL was borrowed
    (together with the USDC collateral). No separate payment for it.

No price oracle, ever. Issuer freezes, wrong transfers, price moves and other outside factors
get a warning in the app, never a rule in the program.

## Main idea

Funds of a party leave a loan in two places only: `accept` (principal and fee) and `pay out`.
Cancel, repay and claim only decide who receives what is inside; cancel and claim move no funds and
leave sol_owed as it is. `refund` returns only the deposit.
Each pay out and each refund pays exactly one person, so nobody's wallet can hold up another's funds.

## Accounts

* **Loan** `L`: canonical program address of ["loan", maker, id as 8 bytes little-endian]. Holds the
  state, the deposit and the SOL side. Never closed.
* **Loan USDC account** `U`: always exactly ATA(L), compared in every action that lists it,
  also when no USDC moves. Holds the USDC side. The app creates it in the same transaction as the
  offer (CreateIdempotent); create checks that it is owned by the Token program.

**Create derives the address of L itself and refuses any other account, also one that signs.** The
System program accepts any L that signed the transaction, so signing with the seeds is not enough: a
maker could pass a key of its own and later take the USDC out of U.

Every other action first checks that L is owned by this program and has the exact state length, then
its own phase. That is enough: anyone can make an account of zeros that belongs to this program, but
its phase 0 is refused by every action, and only create can write a valid phase. The program calls
only the fixed System and Token program ids.

## State (129 bytes, little-endian, fixed for ever)

| Field | Bytes | Meaning |
|---|---|---|
| phase | 1 | 1 Open, 2 Active, 3 Repaid, 4 Defaulted, 5 Cancelled |
| terms | 30 | side u8 (0 borrower made the offer, 1 lender), kind u8 (0 SOL borrowed, 1 USDC borrowed), P principal u64, C collateral u64, R repayment u64, T seconds u32 |
| deadline | 8 | i64, 0 until accepted |
| ended_at | 8 | i64, time of cancel, repay or claim, 0 before. Never used in a decision |
| borrower, lender | 64 | both are the maker at create; accept overwrites the other one with the taker |
| id, bump | 9 | |
| sol_owed | 8 | the exact SOL that belongs to a party, never calculated from a balance |
| usdc_paid | 1 | the USDC payout has been made |

* First byte of each field: phase 0, side 1, kind 2, P 3, C 11, R 19, T 27, deadline 31, ended_at 39,
  borrower 47, lender 79, id 111 (8 bytes), bump 119, sol_owed 120, usdc_paid 128. All numbers in
  the state, in the call data and in the seeds are little-endian.
* The phases move only Open -> Active -> Repaid | Defaulted, and Open -> Cancelled. The last three
  are final. An account full of zeros has no valid phase.
* **Maker** = the borrower or the lender, depending on side.
* The terms are stored as one block and always compared as one block.

## Actions

| Action | Signer | Checks | Effect |
|---|---|---|---|
| 0 create (id, terms) | maker | L is the derived address (the System program enforces that it is empty and System-owned; SOL already there is fine); U; side and kind valid; P + fee fits in u64 | If L holds less than the rent minimum for its size (Rent sysvar, read in this call), the maker pays the difference (System: CreateAccountAllowPrefund). Then the maker's side moves in, in full: C, or P + fee. sol_owed = the locked SOL or 0. Open. |
| 1 cancel | maker | Open | Cancelled. |
| 2 accept (terms) | taker | Open; terms equal the stored ones | The taker is written into its field first. The taker's side moves into L or U. P then goes from L or U to the borrower and the fee to the treasury, never directly from the taker. deadline = now + T. sol_owed = C if the collateral is SOL, else 0. Active. |
| 3 repay (terms, borrower) | any payer | Active; terms and borrower equal the stored ones | R moves in. If the principal is SOL, sol_owed = R; otherwise it stays C. Repaid. The time does not matter. |
| 4 claim | lender | Active; now >= deadline | Defaulted. |
| 5 pay out (coin) | nobody | Repaid, Defaulted or Cancelled | Pays one person. See below. |
| 6 refund | nobody | as pay out, and sol_owed = 0 and usdc_paid | Everything in L above the present rent minimum goes to the maker; if L holds that or less, nothing, and the call still succeeds. |

Call data = action u8, then the values in brackets. Any other length, action, side, kind or coin
(0 SOL, 1 USDC) is refused. Fee = P / 100, plus 1 if there is a remainder.

**Who gets what:** the coin of the principal goes to the lender and the coin of the collateral to
the borrower. After a default they swap. After a cancel both are the maker.

* **USDC:** the whole balance of U goes to the receiver, then U is closed into L and usdc_paid is
  set.
* **SOL:** exactly sol_owed goes to the receiver; sol_owed = 0.

The refund is all that L holds above the present rent minimum: normally the deposit of U and any SOL sent
there by mistake. pay out and refund may be repeated.
They then move only what was sent by mistake in the meantime, or what a fall of the rent has freed,
always to the same people; with nothing to move they do nothing. A USDC payout without U fails. The
usual end is one transaction with USDC, SOL, refund; if it fails, each is sent alone.

**One rule for all outgoing funds** (P, fee, payouts): USDC goes to the ATA of the stored key, or
of the treasury, and that account must still belong to that key. SOL goes to the stored key
itself, or the treasury, as a direct credit.

**Incoming funds:** SOL comes from the signer's own System account without data. USDC comes from any
token account the signer may spend from, with that signer as authority. L's seeds are used only to
create L, to move USDC out of U and to close U. The source can never be U: only L may spend from it.

**Zero and repeated accounts are fine.** P, C and R may be zero and no action refuses a zero amount.
A transfer of zero is not made, and the accounts used only for it are not looked at.
No action asks for accounts to be different: receiver = maker, taker = maker, payer = a party and
a party = the treasury all work.

**Order inside every action:** calls to other programs first, direct SOL moves last, each on a
freshly read balance. The new state is saved before direct SOL moves.

### Account lists (s signer, w writable)

Exactly these accounts, in this order; any other number is refused. L, U and the signer are always
checked. An account that a case does not use is not looked at. The System and Token slots are not
compared, because only the fixed ids are ever called. USDC moves with the plain Token Transfer, so no
mint account is passed. The caller must mark w; the network enforces it.

| Action | Accounts |
|---|---|
| create | maker (s,w), L (w), U (w), maker's USDC source (w), System, Token |
| cancel | maker (s), L (w) |
| accept | taker (s,w), L (w), U (w), taker's USDC source (w), borrower's receiving account (w), treasury's receiving account (w), System, Token |
| repay | payer (s,w), L (w), U (w), payer's USDC source (w), System, Token |
| claim | lender (s), L (w) |
| pay out SOL | L (w), receiver (w) |
| pay out USDC | L (w), receiver's ATA (w), U (w), Token |
| refund | L (w), maker (w) |

A receiving account is the wallet for SOL and the ATA for USDC.

### Error codes (fixed for ever)

101 call data, 102 wrong account or number of accounts, 103 missing signature, 104 not a loan of this
program, 105 wrong phase or not yet paid out, 106 terms or borrower differ, 107 too early, 108 amount
or deadline too large, 109 token account missing or not the receiver's. Errors of the System and Token
programs and of the network pass through unchanged. Which of several errors comes first is not promised.

## Fixed addresses

* USDC mint, mainnet: EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v. Devnet:
  4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU.
* Treasury on devnet: an ordinary wallet, as in the code (decided 2026-12-23).
* Treasury on mainnet: **address still open.** A Squads 2-of-3, withdrawals tested first: the VAULT address, not the multisig account.
* Exactly two builds, devnet and mainnet. A build must name its network, else it does not compile. No
  placeholder values. The tests run the devnet build; one test also runs a copy with the mainnet mint and a
  multisig vault as treasury. The mainnet build does not compile before its treasury is chosen, and then all
  tests run on it too.
* The devnet program stays upgradable during testing. Making it immutable is the last devnet step, once the
  owner is happy with the program (decided 2026-12-23). Mainnet follows after that.
* The build command is `cargo build-sbf --arch v3 --tools-version v1.56 -- --features <network> --locked`.
  Version 1.56 gives the same file as 1.54, byte for byte, and has a repaired linker. Do not use another
  version.
* `--arch v3` is needed. Since 2026-12-10 mainnet refuses to deploy an older format or to make it immutable
  (SIMD-0500), and it may stop running old formats one day.
* Write the mainnet treasury on ONE line, in the place of the `compile_error!` line, and do not run
  `cargo fmt` after that. Then build this final source for devnet: the SHA-256 must still be
  e0f6c563c113b039924fe257800e1f214e2d81fa09c65e9ba413c16005fc7a9a. This shows that nothing else was
  changed, except code marked `mainnet`, which this build leaves out. Check by eye that only the two lines
  MINT and TREASURY are marked so.
* The test of the compiled file must pass on the very file that is deployed.
* Use a new program address. If the program changes after its first mainnet deployment, deploy it to
  another new address instead of upgrading, because receipts of an older build would stay.
* Before the mainnet program is made immutable, in this order:
  1. Run all tests on the final file, except `guide/run.sh` and `plant.py`, which are only for devnet. Use a
     new terminal and first type `export LOAN_TREASURY=ADDRESS`, by hand from the owner's decision, never
     copied from `lib.rs`. Set no other LOAN_ variable. `run-all.sh` prints the hash of the file that it
     tested; it must not be the devnet hash above. `compiled.rs` checks both addresses in it. Then run the
     tests once more for x86-64, because mainnet uses a faster engine that exists only there. On a Mac, in
     `tests`, after `run-all.sh`: `rustup target add x86_64-apple-darwin`, then
     `cargo test --target x86_64-apple-darwin --locked --tests`.
  2. A second person builds the file and gets the same hash.
  3. Create the treasury's USDC account, keep some SOL in the treasury, and take SOL and USDC out of it once.
  4. Deploy, but do not announce the address yet. Dump the program from mainnet: its first bytes, as many as the
     tested file has, must have the hash of the tested file. After them only zeros may follow.
  5. With small amounts of your own, run one real loan of each of the four kinds to the end: offered by the
     borrower or by the lender, with SOL or with USDC borrowed. At least one is repaid and at least one is claimed. Also cancel one offer. The fees must arrive in the treasury.
  6. Make the program immutable. `solana program show` must print `Authority: none`. Dump it again and
     compare the hash again. Only then announce the address, the hash and the size of the file.
  7. The key file of the program address has no power over the program or the loans after that. Decide
     whether to keep or to delete it.

## Must always be true

1. Until both sides are paid, SOL in L >= sol_owed + the rent minimum at create, and USDC in U >= the
   USDC held (table below). After that, a refund never takes L below the rent minimum of that moment.
2. L is never closed and none of its terms ever change. An address belongs to one offer for ever.
3. Funds leave a wallet only with the signature of its owner or an approved delegate, and a loan only
   to the parties and the treasury, each owed amount once. Besides that only the deposit, stray funds
   and freed rent leave, to the receivers named above.
4. The three final phases are never left.
5. Repay and claim use no account of the other party. Until the deadline only a full repayment can end
   an active loan. Apart from the payer's own account, only a freeze of U or an outage of the
   Token program can stop a USDC repayment.
6. In a final phase everything owed can be paid out, given a working account of the person who is paid in
   that call, U not frozen, no outage of the Token program, and after a rent rise a little extra SOL. No
   payout depends on the other party or on the maker's refund.

| USDC held for a party | SOL borrowed | USDC borrowed |
|---|---|---|
| Open, Cancelled | C if the borrower made the offer, else 0 | P + fee if the lender made it, else 0 |
| Active, Defaulted | C | 0 |
| Repaid | C | R |

Always 0 once usdc_paid is set.

## Rules for apps and other programs

* **Repay, claim and cancel must never depend on a payout.** Send payouts as separate, later transactions.
  For comfort, the payout to the person protected by the action may be added; if that fails, send the action
  alone at once. Only before a SOL repayment first check U and the borrower's USDC account: if one of them
  cannot move USDC, warn the payer that the USDC collateral stays stuck. Send a cancel without payouts,
  except a payout that a new offer in the same transaction needs: one unit of USDC that a stranger sent to U
  can make the USDC payout fail, and the offer would stay open. Never bundle the other side's payout: that
  side could break its own account and so stop a repayment until the deadline. A program cannot catch a
  failed call: the whole transaction ends. So it must offer repay, claim and cancel without any payout.
* The terms and borrower passed to accept and repay must come from what the user saw and signed,
  never be read from L in the same call. A program that repays only its own loans passes its own address and
  compares the address of L (see below).
* **Reading a loan:** first check that this program owns it, that it has 129 bytes and that the phase is
  1 to 5. In Open and Cancelled there is no second party: borrower and lender are both the maker, so
  ask "am I the borrower or the lender?" only in phases 2, 3 and 4. In
  Open and Active the amounts inside are locked, not payable; the debt of an Active loan is R in the
  coin of the principal. At the end: Repaid, R goes to the lender and C to the borrower; Defaulted, C goes
  to the lender and nothing else is owed; Cancelled, the maker gets its own side back (C, or P and the fee). The SOL part is
  unpaid while sol_owed > 0, a USDC part while usdc_paid = 0; usdc_paid = 0 alone does not mean that
  USDC is owed. Never judge by the balance or existence of U. Overdue is not a default until the phase says so.
* Anyone can repay an active loan and trigger payouts at any moment. Read the loan when you use it,
  and book what you receive from the phase and the terms, never from the change of your balance
  around a payout. Each part is booked once per loan address:
  * **The borrower receives funds twice.** P arrives at accept, for a borrower's offer inside a
    stranger's transaction, so your own code does not run then. Book P when you see phase 2, 3 or 4,
    never in 5, and separately from what the end gives you.
  * What the end gives you: book it when the phase is final **and** that coin is paid out (sol_owed = 0,
    or usdc_paid = 1). Before that the funds are not in your account yet.
  * The maker's storage deposit for L leaves the maker's wallet on top of its side. A program can send
    the rent for 129 bytes to L before create, so that only its side is taken from it. The refund's
    amount is recorded nowhere: treat it as extra funds. It includes the deposit of U, also when
    somebody else paid for U. After a rent rise it can be smaller or 0.
* A program that repays without a signing user must compare the address of L and the terms with what it stored
  itself. Two loans can have equal terms.
* A signature given to a program can be used for any loan action in that call. Sign only for programs you
  trust. At most three programs can stand above this one. The compute cost depends on the addresses and
  on the Token program: simulate and leave room.
* A refused transaction still costs the network fee. An allowance that an owner gave to itself limits
  its own payments: revoke it first.
* Maker and taker may be the same. A program that keeps a list of its loans must refuse its own offer.
* An overdue loan stays Active until somebody repays it or the lender claims. The borrower cannot end
  it without repaying, so a program must not wait for its end to free other funds.
* A signed but unused create, accept or repay can land for that one address as long as its transaction is valid:
  briefly for a normal one, without end for a durable nonce or a multisig proposal. Retry a create with the same
  id until it has landed or can no longer land. Replace an offer with cancel and the new create in one
  transaction, with a new id: the old one can never be used again. The old side comes back only with
  the payout, so the maker needs the funds twice or puts the payout between the two. Do not accept a second offer while the first accept can still land.
* Multisigs and time locks: propose repay, claim and cancel alone; whoever executes an accept adds
  CreateIdempotent as an instruction before it. Approve a repayment early enough for the time lock. An approved
  create or accept does not expire, also not after a refused execution. The maker of a borrower's USDC offer can
  make accepts fail and work again by giving its USDC account away and taking it back. So put a clock check
  directly before the create or accept, in the same approved transaction, or cancel the proposal when unwanted.
  Never put one before a repay, claim or cancel.
* Programs: use a System-owned address without data as maker, taker and payer. An account with data
  can receive borrowed SOL but cannot pay it back itself. Move its SOL to such a System-owned address
  in a separate instruction before the repay; doing both in one instruction normally fails.
* Through another program, a direct SOL credit to an executable account (a key where a program is
  deployed) fails. This affects payouts, the refund and accept; sent directly they work. PDAs and Squads vaults are fine. A program must
  never depend on making a payout itself by CPI.
* A plain transfer to a loan is never a repayment. Always use repay.
* Never turn a wallet with open loans or unpaid payouts into a program or assign it to another program: the
  loan pays it normally, but a plain transfer can no longer take that SOL out.
* A multisig of the Token program itself (not Squads) cannot pay USDC into a loan directly. It can approve a
  normal wallet for the exact amount. That is fine for a repay; in a create or accept that wallet becomes the
  party and is paid.
* Before an accept or a USDC payout, create a missing receiving USDC account with CreateIdempotent in the
  same transaction. The caller pays its deposit.
* Before create and accept, check that the user's own USDC account is missing, or belongs to the user
  and is not frozen. Before accept also check that U is not frozen. Show the terms to the user and warn
  about unusual ones: the program accepts R below P, R far above P, P = 0 and T = 0.
* The refund needs both payouts, the USDC payout also when no USDC is owed.
* After a rise of the network's rent, the accept of a lender's SOL offer and a SOL payout may need a little
  extra SOL in L. By today's network rules a repay, claim or cancel never does. A tiny SOL amount to an
  empty wallet may need extra SOL at that wallet. Add the missing SOL in the same transaction, and put the
  USDC payout before the SOL payout. What L is missing stays in L. A wallet that pays SOL should keep at
  least the minimum of an empty wallet, or be empty and get exactly what it pays in the same transaction.
  Otherwise the network can refuse the transaction: anybody can send 1 lamport to a wallet that would end
  with nothing.
* The deadline follows the network's clock, which can differ from a normal clock, above all after a
  network stop. Others can crowd a loan account on purpose. Repay well before the deadline and claim
  soon after it.
* Act outside the chain only after the transaction is finalized.

## Accepted risks

* An old offer can be taken after the price has moved. An approved accept that does not expire can land
  late, also after it was refused once. The maker of a borrower's USDC offer can choose when.
* Circle can freeze a party's account (its payout waits) or U itself. While U is frozen, the USDC
  in it is stuck and a USDC loan cannot be repaid, but the lender can still claim the SOL
  collateral at the deadline. Anyone can send USDC to U, so somebody could try to provoke a
  freeze. An offer with frozen collateral can be accepted; the app warns.
* Someone who sends a repayment as a plain transfer must still call repay, so pays twice.
* A very short T starts when a stranger accepts. The app warns and notifies.
* Cooperating parties can declare a small P, or P = 0, and avoid the fee.
* A party with a broken USDC account holds up its own payout and the maker's refund (normally under 0.01
  SOL, plus any SOL sent there by mistake), never what the other side is owed. If it gave that account to
  another owner, possibly for ever.
* The receipt's part of the deposit never comes back, also for a cancelled offer. After a rent rise it is larger
  and can take the deposit of U too.
* Receipts can be made cheaply with oneself, so a score built on them must not trust them blindly.
* Other tokens sent to L are stuck, and so is USDC sent to an account of L other than U. SOL sent to L goes
  to the maker with the refund, except what L needs after a rent rise.
* If the treasury's USDC account does not work, no offer in which USDC is borrowed can be accepted. If its
  wallet is empty, very small SOL loans are refused until somebody sends it a little SOL. The treasury's
  owner can cause both on purpose. Running loans, payouts and cancel are never affected.
* If the network ever sets the price of storage to exactly 0, make and accept no offers: the record of an offer
  made at that price can disappear, and its funds can then be taken, also after the price has risen again. The
  funds in offers made before are safe; only their receipts can disappear.
* The program needs the System, Token and associated token programs. The network can replace them, and this
  program cannot be adapted. If a new version worked differently, USDC in open loans could be stuck, and loans
  could perhaps no longer be repaid.
