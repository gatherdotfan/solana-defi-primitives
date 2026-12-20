import Std
namespace SoloVault
abbrev Key := Fin (2^256)
def maxLamports : Nat := 2^64 - 1
structure Config where
  recipient : Key
  authority : Key
  backup : Option Key
  vaultId : Fin (2^64)
  bump : Fin 256
  deriving DecidableEq
structure State where
  config : Option Config
  vault : Nat
  recipient : Nat
  deriving DecidableEq
structure Context where
  vaultKey : Key
  recipientKey : Key
  signerKey : Key
  signed : Bool
  backupSigned : Bool
  backupKey : Option Key
  distinctAccounts : Prop
  vaultWritable : Prop
  recipientWritable : Prop
  validSystem : Prop
  recipientSystemOwned : Prop
  recipientEmpty : Prop
  recipientNonExecutable : Prop
  vaultUninitializedSystem : Prop
  vaultOwnedValidNonExecutable : Prop
  canonical : Config → Prop
  reserve : Nat

def Authorized (c : Config) (e : Context) : Prop :=
  e.signed = true ∧ (e.signerKey = c.authority ∨ c.backup = some e.signerKey)
def Separated (c : Config) : Prop :=
  c.recipient ≠ c.authority ∧ ∀ b, c.backup = some b → b ≠ c.recipient ∧ b ≠ c.authority

def CreateAllowed (s : State) (c : Config) (e : Context) : Prop :=
  s.config = none ∧ Separated c ∧ e.distinctAccounts ∧ e.vaultWritable ∧
  e.validSystem ∧ e.vaultUninitializedSystem ∧ e.recipientSystemOwned ∧
  e.recipientEmpty ∧ e.recipientNonExecutable ∧ e.canonical c ∧
  e.recipientKey = c.recipient ∧ e.vaultKey ≠ c.recipient ∧
  e.signerKey = c.authority ∧ e.signed = true ∧
  e.backupKey = c.backup ∧ (c.backup.isSome = true → e.backupSigned = true) ∧
  e.reserve ≤ s.vault ∧ 0 < s.vault ∧ s.vault ≤ maxLamports ∧ s.recipient ≤ maxLamports

def WithdrawAllowed (s : State) (c : Config) (e : Context) (amount : Nat) : Prop :=
  s.config = some c ∧ Authorized c e ∧ e.distinctAccounts ∧
  e.vaultWritable ∧ e.recipientWritable ∧ e.vaultOwnedValidNonExecutable ∧
  e.canonical c ∧ e.recipientKey = c.recipient ∧ e.vaultKey ≠ c.recipient ∧
  0 < amount ∧ amount ≤ maxLamports ∧ amount ≤ s.vault ∧
  e.reserve ≤ s.vault - amount ∧ 0 < s.vault - amount ∧
  s.recipient + amount ≤ maxLamports
inductive Action where
  | create (c : Config)
  | withdraw (amount : Nat)
  | deposit (amount : Nat)
  | reject
/-- Deposit is external; its funding source is outside the two-account state. -/
inductive Step (e : Context) : State → Action → State → Prop where
  | create (s c) (allowed : CreateAllowed s c e) :
      Step e s (.create c) { s with config := some c }
  | withdraw (s c amount) (allowed : WithdrawAllowed s c e amount) :
      Step e s (.withdraw amount) { s with vault := s.vault - amount, recipient := s.recipient + amount }
  | deposit (s amount) (bounded : s.vault + amount ≤ maxLamports) :
      Step e s (.deposit amount) { s with vault := s.vault + amount }
  | reject (s) : Step e s .reject s

theorem immutable {e s a t c} (h : Step e s a t) (initialized : s.config = some c) :
    t.config = some c := by
  cases h with
  | create c allowed => simp [CreateAllowed, initialized] at allowed
  | withdraw => exact initialized
  | deposit => exact initialized
  | reject => exact initialized

theorem no_reinitialization {e s t c newConfig} (initialized : s.config = some c) :
    ¬ Step e s (.create newConfig) t := by
  intro h
  cases h with
  | create c allowed => simp [CreateAllowed, initialized] at allowed

theorem authorization {e s a t} (h : Step e s a t) (decreased : t.vault < s.vault) :
    ∃ c, s.config = some c ∧ Authorized c e := by
  cases h with
  | create => simp_all
  | withdraw c amount allowed => exact ⟨c, allowed.1, allowed.2.1⟩
  | deposit => simp_all; omega
  | reject => simp_all

theorem reserve_preservation {e s t amount} (h : Step e s (.withdraw amount) t) :
    e.reserve ≤ t.vault ∧ 0 < t.vault := by
  cases h with
  | withdraw c amount allowed =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, hp, _⟩ := allowed
    exact ⟨hr, hp⟩

theorem conservation {e s t amount} (h : Step e s (.withdraw amount) t) :
    t.vault + t.recipient = s.vault + s.recipient := by
  cases h with
  | withdraw c amount allowed =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := allowed
    simp only
    omega

theorem withdrawal_destination {e s t amount} (h : Step e s (.withdraw amount) t) :
    ∃ c, s.config = some c ∧ e.recipientKey = c.recipient ∧
      t.recipient = s.recipient + amount ∧ t.config = s.config := by
  cases h with
  | withdraw c amount allowed =>
    obtain ⟨hc, _, _, _, _, _, _, hr, _⟩ := allowed
    exact ⟨c, hc, hr, rfl, rfl⟩

def credit (ledger : Key → Nat) (recipient : Key) (amount : Nat) : Key → Nat :=
  fun key => if key = recipient then ledger key + amount else ledger key

theorem only_recipient_credited (ledger : Key → Nat) (recipient key : Key) (amount : Nat)
    (other : key ≠ recipient) : credit ledger recipient amount key = ledger key := by
  simp [credit, other]

/-- The modeled withdrawal's complete balance effect on an external ledger. -/
def withdrawalLedger (e : Context) (s : State) (amount : Nat)
    (ledger : Key → Nat) : Key → Nat :=
  fun key => if key = e.vaultKey then s.vault - amount
    else credit ledger e.recipientKey amount key

theorem destination_confinement {e s t amount}
    (h : Step e s (.withdraw amount) t) (ledger : Key → Nat)
    (vaultMatches : ledger e.vaultKey = s.vault) :
    ∃ c, s.config = some c ∧ e.recipientKey = c.recipient ∧
      ∀ key, key ≠ c.recipient → withdrawalLedger e s amount ledger key ≤ ledger key := by
  obtain ⟨c, hc, hr, _, _⟩ := withdrawal_destination h
  refine ⟨c, hc, hr, ?_⟩
  intro key other
  by_cases isVault : key = e.vaultKey
  · subst key
    simp only [withdrawalLedger, vaultMatches]
    exact Nat.sub_le _ _
  · simp [withdrawalLedger, isVault, credit, hr, other]

theorem positive_transfer {e s t amount} (h : Step e s (.withdraw amount) t) :
    t.vault < s.vault ∧ s.recipient < t.recipient := by
  cases h with
  | withdraw c amount allowed =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, _, ha, _⟩ := allowed
    simp only
    omega
inductive Trace : State → State → Prop where
  | refl (s) : Trace s s
  | next {s t u e a} : Step e s a t → Trace t u → Trace s u

theorem trace_immutable {s t c} (h : Trace s t) (initialized : s.config = some c) :
    t.config = some c := by
  induction h with
  | refl => exact initialized
  | next step _ ih => exact ih (immutable step initialized)

#print axioms immutable
#print axioms no_reinitialization
#print axioms authorization
#print axioms reserve_preservation
#print axioms conservation
#print axioms destination_confinement
#print axioms only_recipient_credited
#print axioms positive_transfer
#print axioms trace_immutable
end SoloVault
