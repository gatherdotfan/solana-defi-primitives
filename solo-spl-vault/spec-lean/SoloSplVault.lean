import Std
namespace SoloSplVault
abbrev Key := Fin (2^256)
def maxTokens : Nat := 2^64 - 1
structure Config where
  mint : Key
  recipient : Key
  recipientOwner : Key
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
  recipientOwner : Key
  custody : Key
  /-- Runtime checks: exact ABI, privileges, owners, valid token layouts, canonical
      PDA, unfrozen non-native accounts and clean custody permissions. -/
  runtimeValid : Prop
  /-- Creation additionally checks System-empty state, current rent, separated
      keys and recipient owner, and both enabled authority signatures. -/
  creationValid : Config → Prop
  backupSigner : Option Key
  backupSigned : Bool

def Authorized (c : Config) (e : Context) : Prop :=
  e.signed = true ∧ (e.signer = c.authority ∨ c.backup = some e.signer)
structure WithdrawAllowed (s : State) (c : Config) (e : Context) (n : Nat) : Prop where
  initialized : s.config = some c
  authorized : Authorized c e
  runtime : e.runtimeValid
  mint : e.mint = c.mint
  recipient : e.recipient = c.recipient
  recipientOwner : e.recipientOwner = c.recipientOwner
  custody : e.custody = c.custody
  separated : c.custody ≠ c.recipient
  positive : 0 < n
  available : n ≤ s.vault
  bounded : s.recipient + n ≤ maxTokens
structure CreateAllowed (s : State) (c : Config) (e : Context) : Prop where
  empty : s.config = none
  runtime : e.creationValid c
  primary : e.signer = c.authority
  primarySigned : e.signed = true
  backup : e.backupSigner = c.backup
  backupSigned : c.backup.isSome = true → e.backupSigned = true
  recipient : e.recipient = c.recipient
  recipientOwner : e.recipientOwner = c.recipientOwner
  mint : e.mint = c.mint
  custody : e.custody = c.custody
  ownerSeparated : c.recipientOwner ≠ c.authority ∧
    ∀ b, c.backup = some b → c.recipientOwner ≠ b
  separated : c.authority ≠ c.recipient ∧ c.custody ≠ c.recipient ∧
    ∀ b, c.backup = some b → b ≠ c.authority ∧ b ≠ c.recipient

inductive Action where
  | create (c : Config)
  | withdraw (n : Nat)
  | deposit (n : Nat)
  | reject
inductive Step (e : Context) : State → Action → State → Prop where
  | create (s c) (allowed : CreateAllowed s c e) :
      Step e s (.create c) { s with config := some c }
  | withdraw (s c n) (allowed : WithdrawAllowed s c e n) :
      Step e s (.withdraw n) { s with vault := s.vault - n, recipient := s.recipient + n }
  | deposit (s n) (available : n ≤ s.donor) (bounded : s.vault + n ≤ maxTokens) :
      Step e s (.deposit n) { s with vault := s.vault + n, donor := s.donor - n }
  | reject (s) : Step e s .reject s

theorem immutable {e s a t c} (h : Step e s a t) (initialized : s.config = some c) :
    t.config = some c := by
  cases h with
  | create c allowed => have h := allowed.empty; simp_all
  | withdraw => exact initialized
  | deposit => exact initialized
  | reject => exact initialized

theorem no_reinitialization {e s t c newConfig} (initialized : s.config = some c) :
    ¬ Step e s (.create newConfig) t := by
  intro h
  cases h with
  | create c allowed => have h := allowed.empty; simp_all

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

theorem creation_authorization {e s t c} (h : Step e s (.create c) t) :
    e.signer = c.authority ∧ e.signed = true ∧
      e.backupSigner = c.backup ∧ (c.backup.isSome = true → e.backupSigned = true) := by
  cases h with
  | create c allowed =>
    exact ⟨allowed.primary, allowed.primarySigned, allowed.backup, allowed.backupSigned⟩

/-- The modeled balances lie in the classic token account u64 range. -/
def WellFormed (s : State) : Prop :=
  s.vault ≤ maxTokens ∧ s.recipient ≤ maxTokens ∧ s.donor ≤ maxTokens

theorem step_wellFormed {e s a t} (h : Step e s a t) (wf : WellFormed s) :
    WellFormed t := by
  rcases wf with ⟨hv, hr, hd⟩
  cases h with
  | create => exact ⟨hv, hr, hd⟩
  | withdraw c n allowed =>
    exact ⟨Nat.le_trans (Nat.sub_le _ _) hv, allowed.bounded, hd⟩
  | deposit n available bounded =>
    exact ⟨bounded, hr, Nat.le_trans (Nat.sub_le _ _) hd⟩
  | reject => exact ⟨hv, hr, hd⟩

theorem trace_wellFormed {s t} (h : Trace s t) (wf : WellFormed s) :
    WellFormed t := by
  induction h with
  | refl => exact wf
  | next step _ ih => exact ih (step_wellFormed step wf)

theorem trace_conservation {s t} (h : Trace s t) :
    t.vault + t.recipient + t.donor = s.vault + s.recipient + s.donor := by
  induction h with
  | refl => rfl
  | next step _ ih => exact ih.trans (conservation step)

/-- Connect the separate full ledger effect to the transition's two balances.
    Other accounts remain unchanged; donor is not a withdrawal account. -/
theorem withdrawal_ledger_correspondence {e s t n}
    (h : Step e s (.withdraw n) t) (ledger : Key → Nat)
    (ledgerMatches : ∀ c, s.config = some c →
      ledger c.custody = s.vault ∧ ledger c.recipient = s.recipient) :
    ∃ c, s.config = some c ∧
      withdrawalLedger c n ledger c.custody = t.vault ∧
      withdrawalLedger c n ledger c.recipient = t.recipient ∧
      ∀ key, key ≠ c.custody → key ≠ c.recipient →
        withdrawalLedger c n ledger key = ledger key := by
  cases h with
  | withdraw c n allowed =>
    obtain ⟨hv, hr⟩ := ledgerMatches c allowed.initialized
    refine ⟨c, allowed.initialized, ?_, ?_, ?_⟩
    · simp [withdrawalLedger, hv]
    · simp [withdrawalLedger, Ne.symm allowed.separated, hr]
    · intro key hc hr
      simp [withdrawalLedger, hc, hr]

/-- Explicit little-endian byte serialization, independent of Rust's encoder.
    Keys are abstract integers serialized as 32 little-endian bytes. Rust keys
    are raw arrays: their correspondence to these integers is not proved.
    Equality preservation is proved, not correspondence to compiled Rust. -/
def leBytes (width value : Nat) : List (Fin 256) :=
  (List.range width).map (fun i => ⟨value / 256^i % 256, Nat.mod_lt _ (by decide)⟩)

def configBytes (c : Config) : List (Fin 256) :=
  [83, 79, 76, 79, 83, 80, 76, 50, 2, if c.backup.isSome then 1 else 0] ++
  leBytes 32 c.mint.val ++ [c.decimals] ++
  leBytes 32 c.recipient.val ++ leBytes 32 c.custody.val ++
  leBytes 32 c.authority.val ++
  leBytes 32 (c.backup.map Fin.val |>.getD 0) ++
  leBytes 8 c.vaultId.val ++ [c.bump] ++ leBytes 32 c.recipientOwner.val

theorem configBytes_length (c : Config) : (configBytes c).length = 212 := by
  simp [configBytes, leBytes]

def stateBytes (s : State) : Option (List (Fin 256)) := s.config.map configBytes

theorem step_bytes_immutable {e s a t c} (h : Step e s a t)
    (initialized : s.config = some c) : stateBytes t = stateBytes s := by
  simp [stateBytes, initialized, immutable h initialized]

theorem trace_bytes_immutable {s t c} (h : Trace s t)
    (initialized : s.config = some c) : stateBytes t = stateBytes s := by
  simp [stateBytes, initialized, trace_immutable h initialized]

/-- The runtime-supplied current token owner must equal the immutable owner. -/
theorem recipient_owner_confinement {e s t n} (h : Step e s (.withdraw n) t) :
    ∃ c, s.config = some c ∧ e.recipientOwner = c.recipientOwner := by
  cases h with
  | withdraw c n allowed => exact ⟨c, allowed.initialized, allowed.recipientOwner⟩

theorem changed_recipient_owner_rejected {e s t n c}
    (initialized : s.config = some c) (changed : e.recipientOwner ≠ c.recipientOwner) :
    ¬ Step e s (.withdraw n) t := by
  intro h
  obtain ⟨stored, hs, ho⟩ := recipient_owner_confinement h
  have same : stored = c := Option.some.inj (hs.symm.trans initialized)
  exact changed (same ▸ ho)

theorem creation_records_recipient_owner {e s t c} (h : Step e s (.create c) t) :
    t.config = some c ∧ e.recipientOwner = c.recipientOwner := by
  cases h with
  | create c allowed => exact ⟨rfl, allowed.recipientOwner⟩

#print axioms recipient_owner_confinement
#print axioms changed_recipient_owner_rejected
#print axioms creation_records_recipient_owner
#print axioms immutable
#print axioms no_reinitialization
#print axioms authorization
#print axioms conservation
#print axioms destination_confinement
#print axioms positive_transfer
#print axioms mint_confinement
#print axioms trace_immutable
#print axioms step_wellFormed
#print axioms trace_wellFormed
#print axioms trace_conservation
#print axioms withdrawal_ledger_correspondence
#print axioms configBytes_length
#print axioms step_bytes_immutable
#print axioms trace_bytes_immutable
#print axioms creation_authorization
end SoloSplVault
