import Std
namespace SoloSplVault
abbrev Key := Fin (2^256)
def maxTokens : Nat := 2^64 - 1
structure Config where
  mint : Key
  recipient : Key
  custody : Key
  authority : Key
  backup : Option Key
  decimals : Fin 256
  vaultId : Fin (2^64)
  bump : Fin 256
  deriving DecidableEq
structure State where
  config : Option Config
  vault : Nat
  recipient : Nat
  donor : Nat
  deriving DecidableEq
structure Context where
  signer : Key
  signed : Bool
  mint : Key
  recipient : Key
  custody : Key
  /-- Runtime checks: exact ABI, privileges, owners, valid token layouts, canonical
      PDA, unfrozen non-native accounts and clean custody permissions. -/
  runtimeValid : Prop
  /-- Creation additionally checks System-empty state, current rent, separated
      keys and recipient owner, and both enabled authority signatures. -/
  creationValid : Config → Prop

def Authorized (c : Config) (e : Context) : Prop :=
  e.signed = true ∧ (e.signer = c.authority ∨ c.backup = some e.signer)
structure WithdrawAllowed (s : State) (c : Config) (e : Context) (n : Nat) : Prop where
  initialized : s.config = some c
  authorized : Authorized c e
  runtime : e.runtimeValid
  mint : e.mint = c.mint
  recipient : e.recipient = c.recipient
  custody : e.custody = c.custody
  separated : c.custody ≠ c.recipient
  positive : 0 < n
  available : n ≤ s.vault
  bounded : s.recipient + n ≤ maxTokens
inductive Action where
  | create (c : Config)
  | withdraw (n : Nat)
  | deposit (n : Nat)
  | reject
inductive Step (e : Context) : State → Action → State → Prop where
  | create (s c) (empty : s.config = none) (valid : e.creationValid c) :
      Step e s (.create c) { s with config := some c }
  | withdraw (s c n) (allowed : WithdrawAllowed s c e n) :
      Step e s (.withdraw n) { s with vault := s.vault - n, recipient := s.recipient + n }
  | deposit (s n) (available : n ≤ s.donor) (bounded : s.vault + n ≤ maxTokens) :
      Step e s (.deposit n) { s with vault := s.vault + n, donor := s.donor - n }
  | reject (s) : Step e s .reject s

theorem immutable {e s a t c} (h : Step e s a t) (initialized : s.config = some c) :
    t.config = some c := by
  cases h with
  | create s c empty => simp_all
  | withdraw => exact initialized
  | deposit => exact initialized
  | reject => exact initialized

theorem no_reinitialization {e s t c newConfig} (initialized : s.config = some c) :
    ¬ Step e s (.create newConfig) t := by
  intro h
  cases h with
  | create s c empty => simp_all

theorem authorization {e s a t} (h : Step e s a t) (decreased : t.vault < s.vault) :
    ∃ c, s.config = some c ∧ Authorized c e := by
  cases h with
  | create => simp_all
  | withdraw c n allowed => exact ⟨c, allowed.initialized, allowed.authorized⟩
  | deposit => simp_all; omega
  | reject => simp_all

theorem conservation {e s a t} (h : Step e s a t) :
    t.vault + t.recipient + t.donor = s.vault + s.recipient + s.donor := by
  cases h with
  | create => rfl
  | withdraw c n allowed => have h := allowed.available; simp only; omega
  | deposit n available => simp only; omega
  | reject => rfl

def withdrawalLedger (c : Config) (n : Nat) (ledger : Key → Nat) : Key → Nat :=
  fun key => if key = c.custody then ledger key - n
    else if key = c.recipient then ledger key + n else ledger key

theorem destination_confinement {e s t n} (h : Step e s (.withdraw n) t) (ledger : Key → Nat) :
    ∃ c, s.config = some c ∧ e.recipient = c.recipient ∧
      t.recipient = s.recipient + n ∧
      ∀ key, key ≠ c.recipient → withdrawalLedger c n ledger key ≤ ledger key := by
  cases h with
  | withdraw c n allowed =>
    refine ⟨c, allowed.initialized, allowed.recipient, rfl, ?_⟩
    intro key other
    by_cases source : key = c.custody
    · simp [withdrawalLedger, source]
    · simp [withdrawalLedger, source, other]

theorem positive_transfer {e s t n} (h : Step e s (.withdraw n) t) :
    0 < n ∧ t.vault < s.vault ∧ s.recipient < t.recipient := by
  cases h with
  | withdraw c n allowed =>
    have hp := allowed.positive
    have ha := allowed.available
    simp only
    omega

theorem mint_confinement {e s t n} (h : Step e s (.withdraw n) t) :
    ∃ c, s.config = some c ∧ e.mint = c.mint ∧ e.custody = c.custody := by
  cases h with
  | withdraw c n allowed => exact ⟨c, allowed.initialized, allowed.mint, allowed.custody⟩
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
#print axioms conservation
#print axioms destination_confinement
#print axioms positive_transfer
#print axioms mint_confinement
#print axioms trace_immutable
end SoloSplVault
