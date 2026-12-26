import Core.Funs
/-!
# What is assumed about Solana and about `lib.rs`

The proofs are about `actions.run`, the whole program behind the entry point, translated by Aeneas. It reaches
Solana only through the 20 methods of the trait `Host`, which `lib.rs` implements. This file says what they do.

* `Solana`: what is true WHEN a method succeeds. Enough for "only the right people get the funds".
* `Live`: when a method DOES succeed. Needed for "a correct call works" and "nothing is locked".
* `Possible`: what is true of the accounts of the network at any time, before and after every call.

`Network.lean` shows a small network on which all of it holds at once, and on which calls succeed.
A call that ends with an error or a panic changes nothing: a rule of the network, not part of these files.

Sources, all read: `lib.rs`; pinocchio 0.12.0, pinocchio-system 0.7.1, pinocchio-token 0.8.0, solana-account-view 3.0.0;
[SYS] solana-system-program 4.5.0 `system_processor.rs`; [CTX] solana-transaction-context 4.5.0 `instruction_accounts.rs`;
[INV] solana-program-runtime 4.5.0 `invoke_context.rs`; [RENT] solana-svm 4.5.0 `rent_calculator.rs`;
[TOK] the Token program (p-token) `shared/transfer.rs` and `close_account.rs`; [ATA] the ATA program `processor.rs`.
[TOK] and [ATA] were read as source code from GitHub. `assumptions.rs` compares the clauses about the System, Token and ATA programs, in both directions, with the
real programs, on tens of thousands of random cases; its p-token file has the hash of the Token program on mainnet and devnet (2026-12-23).
-/
open Aeneas Aeneas.Std Result loan_core

namespace Code

/-! ## Bytes -/

/-- The 32 bytes of an address. -/
abbrev Address := List U8

/-- A little-endian number. -/
def le : List U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * le bs

/-- The `n` bytes of `s` from place `i`. -/
def bytes (s : List U8) (i n : Nat) : List U8 := (s.drop i).take n
/-- The `n`-byte number at `i`. -/
def number (s : List U8) (i n : Nat) : Nat := le (bytes s i n)

/-! ## Accounts -/

/-- An account of the Token program for USDC. -/
structure Token where
  /-- the person it belongs to -/
  holder : Address
  amount : Nat
  frozen : Bool
  /-- a person who may also spend from it, and how much -/
  delegate : Option (Address × Nat)
  /-- who may close it: the close authority if there is one, else the holder -/
  closer : Address

inductive Account
  /-- owned by the System program and without data; also an address where nothing exists -/
  | wallet
  /-- owned by the loan program, with any data of any length -/
  | loan (data : List U8)
  | usdc (t : Token)
  /-- everything else: programs, accounts of other programs, other coins -/
  | other

/-- All accounts of the network, by address. Two places in a call with the same address are one account. -/
@[ext] structure Ledger where
  /-- lamports -/
  sol : Address → Nat
  acc : Address → Account

/-- What a person may take out of a token account. A delegate is held to the rest of the permission, even if the
holder named himself. -/
def Token.mayTake (t : Token) (who : Address) (x : Nat) : Prop :=
  match t.delegate with
  | some (d, rest) => if d = who then x ≤ rest else t.holder = who
  | none => t.holder = who

open Classical in
/-- The account after `who` took `x` out. The permission of a delegate shrinks, and ends when it is used up. -/
noncomputable def Token.take (t : Token) (who : Address) (x : Nat) : Token :=
  { t with
    amount := t.amount - x
    delegate := match t.delegate with
      | some (d, rest) => if d = who then (if rest = x then none else some (d, rest - x)) else some (d, rest)
      | none => none }

open Classical in
/-- Overwrites one entry. -/
noncomputable def set {α : Type} (m : Address → α) (k : Address) (x : α) : Address → α := fun j => if j = k then x else m j

open Classical in
/-- Takes `x` from `f` and gives it to `t`. With `f = t` nothing changes, if `x ≤ m f`. -/
noncomputable def move (m : Address → Nat) (f t : Address) (x : Nat) : Address → Nat :=
  fun k => m k - (if k = f then x else 0) + (if k = t then x else 0)

/-- `x` lamports go from `f` to `t`. -/
noncomputable def Ledger.paySol (l : Ledger) (f t : Address) (x : Nat) : Ledger := { l with sol := move l.sol f t x }

open Classical in
/-- `x` USDC go from the token account `f` to the token account `t`, taken by `who`. To itself: nothing changes. -/
noncomputable def Ledger.payUsdc (l : Ledger) (f t who : Address) (x : Nat) : Ledger :=
  if f = t then l else
  match l.acc f, l.acc t with
  | .usdc a, .usdc b =>
    { l with acc := set (set l.acc f (.usdc (a.take who x))) t (.usdc { b with amount := b.amount + x }) }
  | _, _ => l

/-- The data of the loan account `k` becomes `s`. -/
noncomputable def Ledger.write (l : Ledger) (k : Address) (s : List U8) : Ledger := { l with acc := set l.acc k (.loan s) }

/-- The token account `u` is closed and its lamports go to `k`. -/
noncomputable def Ledger.close (l : Ledger) (u k : Address) : Ledger :=
  { sol := move l.sol u k (l.sol u), acc := set l.acc u .wallet }

/-- The USDC in the account at `k`. -/
def Ledger.usdc (l : Ledger) (k : Address) : Nat := match l.acc k with | .usdc t => t.amount | _ => 0

/-! ## One call -/

/-- What is fixed during one call of the program. -/
structure Call where
  /-- how many accounts are listed (9 if there are more: the entry point drops the rest, and no action takes 9), and the address at each place -/
  count : Nat
  keys : Nat → Address
  /-- the addresses that signed, or for which the calling program signs; a mark belongs to the address, not to a place -/
  signed : Address → Prop
  /-- the USDC account (ATA) of a person -/
  ata : Address → Address
  /-- the address for the seeds ["loan", maker, id, bump] of this program; `none` if there is none -/
  derive : Address → Nat → Nat → Option Address
  /-- the canonical address for ["loan", maker, id], and its bump -/
  canonical : Address → Nat → Address × Nat
  treasury : Address
  /-- Everybody who can be a party: the treasury and all addresses that ever sign a call of this program. The proofs work for every such set, so it may also contain
  whoever only could sign. It must stay small enough for `LoanAddress`. -/
  known : Address → Prop
  now : Int
  /-- the present rent minimum for the 129 bytes of a loan -/
  rent : Nat

/-- An address for which this program can sign, made from the address of a KNOWN maker. Known makers are few (say 2^64), so none of their loan addresses is
also the address of something else that is really used: somebody would have to find a collision of SHA-256 (2^128 tries). For makers that nobody ever is this would be false: there
are more seeds than addresses, so some seeds that nobody will ever find give any address, also the one of somebody's USDC account. -/
def Call.LoanAddress (c : Call) (k : Address) : Prop := ∃ maker id bump, c.known maker ∧ c.derive maker id bump = some k

/-- The addresses whose USDC account this program looks at: the parties, the treasury and the loans. -/
def Call.Holder (c : Call) (k : Address) : Prop := c.known k ∨ c.LoanAddress k

/-- With the seeds stored in `s` the program signs for exactly the address `k` (lib.rs 64 to 72): the maker is at 47 if
the borrower made the offer (byte 1 is 0), else at 79; the id is at 111, the bump at 119. -/
def Call.Signs (c : Call) (s : List U8) (k : Address) : Prop :=
  c.derive (bytes s (if number s 1 1 = 0 then 47 else 79) 32) (number s 111 8) (number s 119 1) = some k

/-- No sum of balances passes 64 bits: all SOL is about 6 * 10^17 lamports, and the Token program keeps the supply of a
coin in a u64. -/
def Ledger.Fits (l : Ledger) : Prop :=
  (∀ s : Finset Address, ∑ k ∈ s, l.sol k < 2 ^ 64) ∧ ∀ s : Finset Address, ∑ k ∈ s, l.usdc k < 2 ^ 64

/-- True of the accounts of the network at every moment. `own`: the USDC account of a loan address belongs to it, has no
delegate, and nobody else may close it. The ATA program creates it so [ATA], also before the loan exists; every
change needs the signature of the loan address, and this program signs only for `create_loan`, `usdc_out`, `close`.
`kind`: for the same reason a loan address is either unused (it may hold lamports) or an account of this program [SYS `allocate`, `assign`]. -/
structure Possible (c : Call) (l : Ledger) : Prop where
  fits : l.Fits
  kind : ∀ k, c.LoanAddress k → l.acc k = .wallet ∨ ∃ s, l.acc k = .loan s
  own : ∀ k t, c.LoanAddress k → l.acc (c.ata k) = .usdc t → t.holder = k ∧ t.delegate = none ∧ t.closer = k

variable {H : Type} (J : actions.Host H) (c : Call) (w : H → Ledger) (early : H → Prop)

/-- What the methods do when they succeed. `w h` are the accounts at the moment `h` of the call. -/
structure Solana : Prop where
  /-- lib.rs 75 -/
  count : ∀ h x, J.count h = ok x → x.val = c.count
  /-- lib.rs 78 -/
  key : ∀ h i k, J.key h i = ok k → k.val = c.keys i.val
  /-- An address has 32 bytes [solana-address `Address`]. -/
  address : ∀ i, i < c.count → (c.keys i).length = 32
  /-- lib.rs 81. The mark is one of the transaction or of the calling program's seeds [INV `verify_instruction_accounts`]. -/
  is_signer : ∀ h i b, J.is_signer h i = ok b → (b = true ↔ c.signed (c.keys i.val))
  /-- lib.rs 84 -/
  is_ours : ∀ h i b, J.is_ours h i = ok b → (b = true ↔ ∃ s, (w h).acc (c.keys i.val) = .loan s)
  /-- lib.rs 87 -/
  data_len : ∀ h i x s, (w h).acc (c.keys i.val) = .loan s → J.data_len h i = ok x → x.val = s.length
  /-- lib.rs 90 -/
  data : ∀ h i st s, (w h).acc (c.keys i.val) = .loan s → J.data h i = ok (.Ok st) → st.val = s
  /-- lib.rs 95: 165 bytes, owned by the Token program [pinocchio-token `Account::from_account_view`]. It does not look at the coin,
  so this is stated only for the address of an ATA: there the coin is always USDC and the account always initialised [ATA]. -/
  token : ∀ h i o r, c.Holder o → c.keys i.val = c.ata o → J.token h i = ok r →
    match r with
    | some (k, x) => ∃ t, (w h).acc (c.keys i.val) = .usdc t ∧ k.val = t.holder ∧ x.val = t.amount
    | none => ∀ t, (w h).acc (c.keys i.val) ≠ .usdc t
  /-- lib.rs 99 -/
  lamports : ∀ h i x, J.lamports h i = ok x → x.val = (w h).sol (c.keys i.val)
  /-- lib.rs 103: `find_program_address`. The bump that it finds gives the same address again as a fourth seed. -/
  loan_address : ∀ h m id k b, J.loan_address h m id = ok (k, b) →
    (k.val, b.val) = c.canonical m.val id.val ∧ c.derive m.val id.val b.val = some k.val
  /-- lib.rs 108 -/
  ata : ∀ h o k, J.ata h o = ok k → k.val = c.ata o.val
  /-- lib.rs 114 -/
  treasury : ∀ h k, J.treasury h = ok k → k.val = c.treasury
  /-- lib.rs 117. The clock stands still during a call. -/
  now : ∀ h t, J.now h = ok (.Ok t) → t.val = c.now
  /-- lib.rs 120. The rent stands still during a call. -/
  rent : ∀ h x, J.rent h = ok (.Ok x) → x.val = c.rent
  /-- lib.rs 125, System `CreateAccountAllowPrefund` [SYS `allocate`, `assign`, `transfer`]. `l` must sign, be owned by the System program and
  have no data. If it holds less than the rent minimum, the payer adds exactly what is missing. The new data are zeros. -/
  create_loan : ∀ h p l st h', J.create_loan h p l st = ok (.Ok (), h') →
    let P := c.keys p.val; let L := c.keys l.val; let x := c.rent - (w h).sol L
    (w h).acc L = .wallet ∧ (c.Signs st.val L ∨ c.signed L) ∧
    (x = 0 ∨ (w h).acc P = .wallet ∧ c.signed P ∧ x ≤ (w h).sol P ∧ P ≠ L) ∧
    w h' = ((w h).paySol P L x).write L (List.replicate 129 0#u8)
  /-- lib.rs 137, System `Transfer` [SYS `transfer`, `transfer_verified`; CTX `set_lamports`]: from a signer without data that the System program owns. -/
  sol_in : ∀ h f l x h', x.val ≠ 0 → J.sol_in h f l x = ok (.Ok (), h') →
    let F := c.keys f.val
    (w h).acc F = .wallet ∧ c.signed F ∧ x.val ≤ (w h).sol F ∧ w h' = (w h).paySol F (c.keys l.val) x.val
  /-- lib.rs 142, Token `Transfer` [TOK `process_transfer`]. Both accounts have the same coin; `u` is an ATA, so it is USDC. -/
  usdc_in : ∀ h f u s x h' o, x.val ≠ 0 → c.Holder o → c.keys u.val = c.ata o → J.usdc_in h f u s x = ok (.Ok (), h') →
    let F := c.keys f.val; let U := c.keys u.val; let S := c.keys s.val
    ∃ a b, (w h).acc F = .usdc a ∧ (w h).acc U = .usdc b ∧ a.frozen = false ∧ b.frozen = false ∧
      c.signed S ∧ a.mayTake S x.val ∧ x.val ≤ a.amount ∧ w h' = (w h).payUsdc F U S x.val
  /-- lib.rs 147, the same with the signature of `l`: either the seeds give `l`, or `l` signed from outside. -/
  usdc_out : ∀ h u t l x st h' o, x.val ≠ 0 → c.Holder o → c.keys u.val = c.ata o → J.usdc_out h u t l x st = ok (.Ok (), h') →
    let U := c.keys u.val; let T := c.keys t.val; let L := c.keys l.val
    ∃ a b, (w h).acc U = .usdc a ∧ (w h).acc T = .usdc b ∧ a.frozen = false ∧ b.frozen = false ∧
      (c.Signs st.val L ∨ c.signed L) ∧ a.mayTake L x.val ∧ x.val ≤ a.amount ∧ w h' = (w h).payUsdc U T L x.val
  /-- lib.rs 153, Token `CloseAccount` [TOK `process_close_account`]: only an empty account, signed by who may close it. A freeze does not matter. Stated for
  an account that belongs to a loan: accounts that belong to the System program or the incinerator follow another rule. -/
  close : ∀ h u l st h' t s, (w h).acc (c.keys u.val) = .usdc t → (w h).acc (c.keys l.val) = .loan s →
    t.holder = c.keys l.val → J.close h u l st = ok (.Ok (), h') →
    let U := c.keys u.val; let L := c.keys l.val
    t.amount = 0 ∧ t.closer = L ∧ (c.Signs st.val L ∨ c.signed L) ∧ w h' = (w h).close U L
  /-- lib.rs 158 -/
  save : ∀ h l st h' s, (w h).acc (c.keys l.val) = .loan s → J.save h l st = ok (.Ok (), h') →
    w h' = (w h).write (c.keys l.val) st.val
  /-- lib.rs 162 -/
  set_lamports : ∀ h i x h', J.set_lamports h i x = ok h' → w h' = { w h with sol := set (w h).sol (c.keys i.val) x.val }
  /-- What `known` means. -/
  signer_known : ∀ k, c.signed k → c.known k
  treasury_known : c.known c.treasury
  /-- Nobody has the key of a loan address or of its USDC account: they are derived addresses, and the two programs that can sign
  for them never do so in a call to this program [INV]. -/
  quiet : ∀ k, c.LoanAddress k → ¬ c.signed k ∧ ¬ c.signed (c.ata k)
  /-- lib.rs 38. The treasury is no loan and no USDC account of a loan. Certain once its address is chosen: it must be a key or a
  vault of another program. -/
  treasury_apart : ∀ k, c.LoanAddress k → c.treasury ≠ k ∧ c.treasury ≠ c.ata k

/-- When the methods do succeed. This describes a call that is made properly: every account that changes is marked writable, the
System and Token programs are in the list, the feature `create_account_allow_prefund` of the network is on (SIMD-0312, it is), there are enough compute units, at most three programs stand above this one, and if
one does, nobody who receives SOL is an executable account (sent directly, that works too).
The conditions on the accounts are the same as in `Solana`: so they are exact.
`early h`: no lamports were written directly so far in this call. After a direct write of lamports the network can refuse a call to another program, because its accounts do not add up. -/
structure Live : Prop where
  count : ∀ h, ∃ x, J.count h = ok x
  key : ∀ h i, i.val < c.count → ∃ k, J.key h i = ok k
  is_signer : ∀ h i, i.val < c.count → ∃ b, J.is_signer h i = ok b
  is_ours : ∀ h i, i.val < c.count → ∃ b, J.is_ours h i = ok b
  data_len : ∀ h i, i.val < c.count → ∃ x, J.data_len h i = ok x
  /-- `copy_from_slice` panics for another length. Nothing is borrowed at that time. -/
  data : ∀ h i s, i.val < c.count → (w h).acc (c.keys i.val) = .loan s → s.length = 129 → ∃ st, J.data h i = ok (.Ok st)
  token : ∀ h i, i.val < c.count → ∃ r, J.token h i = ok r
  lamports : ∀ h i, i.val < c.count → ∃ x, J.lamports h i = ok x
  /-- `find_program_address` panics only if none of the 256 bumps gives an address: that never happens for an address that is really used. -/
  loan_address : ∀ h m id, c.known m.val → ∃ r, J.loan_address h m id = ok r
  ata : ∀ h o, c.Holder o.val → ∃ k, J.ata h o = ok k
  treasury : ∀ h, ∃ k, J.treasury h = ok k
  now : ∀ h, ∃ t, J.now h = ok (.Ok t)
  /-- [pinocchio `Rent::try_minimum_balance`]: fails only above 1.7 * 10^12 lamports per byte -/
  rent : ∀ h, ∃ x, J.rent h = ok (.Ok x)
  create_loan : ∀ h p l st, p.val < c.count → l.val < c.count → early h → (w h).Fits →
    let P := c.keys p.val; let L := c.keys l.val; let x := c.rent - (w h).sol L
    (w h).acc L = .wallet → c.Signs st.val L →
    (x = 0 ∨ (w h).acc P = .wallet ∧ c.signed P ∧ x ≤ (w h).sol P ∧ P ≠ L) →
    ∃ h', J.create_loan h p l st = ok (.Ok (), h')
  sol_in : ∀ h f l x, f.val < c.count → l.val < c.count → early h → (w h).Fits →
    let F := c.keys f.val
    (w h).acc F = .wallet → c.signed F → x.val ≤ (w h).sol F → ∃ h', J.sol_in h f l x = ok (.Ok (), h')
  usdc_in : ∀ h f u s x a b, f.val < c.count → u.val < c.count → s.val < c.count → early h → (w h).Fits →
    let S := c.keys s.val
    (w h).acc (c.keys f.val) = .usdc a → (w h).acc (c.keys u.val) = .usdc b → a.frozen = false → b.frozen = false →
    /- a signer that is a wallet, so not a multisig account of the Token program, which needs other signers -/
    (w h).acc S = .wallet → c.signed S → a.mayTake S x.val → x.val ≤ a.amount → ∃ h', J.usdc_in h f u s x = ok (.Ok (), h')
  usdc_out : ∀ h u t l x st a b s, u.val < c.count → t.val < c.count → l.val < c.count → early h → (w h).Fits →
    let L := c.keys l.val
    (w h).acc (c.keys u.val) = .usdc a → (w h).acc (c.keys t.val) = .usdc b → a.frozen = false → b.frozen = false →
    (w h).acc L = .loan s → c.Signs st.val L → a.mayTake L x.val → x.val ≤ a.amount →
    ∃ h', J.usdc_out h u t l x st = ok (.Ok (), h')
  close : ∀ h u l st t s, u.val < c.count → l.val < c.count → early h → (w h).Fits →
    let L := c.keys l.val
    (w h).acc (c.keys u.val) = .usdc t → (w h).acc L = .loan s → t.amount = 0 → t.closer = L → c.Signs st.val L →
    ∃ h', J.close h u l st = ok (.Ok (), h')
  /-- The network lets a program change only the data of its own accounts [CTX `can_data_be_changed`]. -/
  save : ∀ h l st s, l.val < c.count → (w h).acc (c.keys l.val) = .loan s → s.length = 129 →
    ∃ h', J.save h l st = ok (.Ok (), h')
  /-- The network lets a program take lamports only from its own accounts [CTX `set_lamports`]. -/
  set_lamports : ∀ h i x, i.val < c.count → (∃ s, (w h).acc (c.keys i.val) = .loan s) ∨ (w h).sol (c.keys i.val) ≤ x.val →
    ∃ h', J.set_lamports h i x = ok h'
  /-- Everything except a direct write of lamports keeps `early`. -/
  keeps : ∀ h h', early h →
    (∃ p l st, J.create_loan h p l st = ok (.Ok (), h')) ∨ (∃ f l x, J.sol_in h f l x = ok (.Ok (), h')) ∨
    (∃ f u s x, J.usdc_in h f u s x = ok (.Ok (), h')) ∨ (∃ u t l x st, J.usdc_out h u t l x st = ok (.Ok (), h')) ∨
    (∃ u l st, J.close h u l st = ok (.Ok (), h')) ∨ (∃ l st, J.save h l st = ok (.Ok (), h')) → early h'

/-- The last check of the network, after the program [RENT]: every account ends empty, or with the rent minimum of its size, or as
it began. This is enough under the rule of today (SIMD-0392, active on mainnet and devnet) and under the one before it. `least k` is the minimum for the account at `k`. -/
def RentRule (least : Address → Nat) (l l' : Ledger) : Prop :=
  ∀ k, l'.sol k = 0 ∨ least k ≤ l'.sol k ∨ l'.sol k = l.sol k

end Code
