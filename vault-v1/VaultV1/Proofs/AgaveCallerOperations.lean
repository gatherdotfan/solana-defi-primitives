import VaultV1.Proofs.AgaveForeignAccount

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.AgaveCallerOperations
open AgaveAccountAdapter

/-! Account-level continuation/fallback operations. These are reviewed projections
of the pinned BorrowedInstructionAccount setters, not arbitrary unchecked VM
writes. Mapping bytecode, pointer translation, metering and all host syscalls
into these operations remains an external runtime correspondence boundary. -/

def setExecutable (rentExempt : ChainAcct → Bool) (program : Pubkey)
    (writable : Bool) (a : ChainAcct) (value : Bool) : Option ChainAcct :=
  if !rentExempt a || a.owner != program || !writable then none
  else some { a with executable := value }

inductive Operation where
  | lamports (value : UInt64)
  | data (value : ByteArray)
  | length (value : Nat)
  | owner (value : Pubkey)
  | executable (value : Bool)
  | synchronize (directMapping : Bool) (observation : Observation)
  | deserialize (directMapping : Bool) (originalLength maxLength : Nat) (observation : Observation)

def execute (budget : Nat → Nat → Bool) (rentExempt : ChainAcct → Bool)
    (program : Pubkey) (writable : Bool) (operation : Operation) (a : ChainAcct) : Option ChainAcct :=
  match operation with
  | .lamports value => setLamports program writable a value
  | .data value => setData budget program writable a value
  | .length value => setDataLength budget program writable a value
  | .owner value => setOwner program writable a value
  | .executable value => setExecutable rentExempt program writable a value
  | .synchronize mapping observed => synchronize budget program writable mapping a observed
  | .deserialize mapping original maximum observed => deserialize budget program writable mapping original maximum a observed

private theorem lamports_foreign {program : Pubkey} {writable : Bool} {a next : ChainAcct} {value : UInt64}
    (foreign : a.owner ≠ program) (accepted : setLamports program writable a value = some next) :
    next = { a with lamports := value } ∧ a.lamports.toNat ≤ value.toNat := by
  unfold setLamports at accepted
  split at accepted
  · cases accepted
  · rename_i notLess
    split at accepted
    · cases accepted
    · cases accepted
      have noDebit : ¬ value < a.lamports := by
        intro smaller
        apply notLess
        simp [foreign, smaller]
      exact ⟨rfl, by simpa only [UInt64.lt_iff_toNat_lt, Nat.not_lt] using noDebit⟩

/-- Foreign caller/fallback effects are DERIVED from the runtime setter guards.
No ownerRule or desired immutable post-state is assumed. -/
theorem foreign_effect
    {budget : Nat → Nat → Bool} {rentExempt : ChainAcct → Bool}
    {program : Pubkey} {writable : Bool} {operation : Operation} {a next : ChainAcct}
    (foreign : a.owner ≠ program)
    (accepted : execute budget rentExempt program writable operation a = some next) :
    ∃ balance, next = { a with lamports := balance } ∧ a.lamports.toNat ≤ balance.toNat := by
  cases operation with
  | lamports value =>
    obtain ⟨record, monotone⟩ := lamports_foreign foreign accepted
    exact ⟨value, record, monotone⟩
  | data value => simp [execute, setData, canChangeData, foreign] at accepted
  | length value => simp [execute, setDataLength, canChangeData, foreign] at accepted
  | owner value => simp [execute, setOwner, foreign] at accepted
  | executable value => simp [execute, setExecutable, foreign] at accepted
  | synchronize mapping observed =>
    obtain ⟨record, monotone, _, _⟩ := AgaveForeignAccount.synchronize_foreign foreign accepted
    exact ⟨observed.lamports, record, monotone⟩
  | deserialize mapping original maximum observed =>
    obtain ⟨record, monotone, _, _⟩ := AgaveForeignAccount.deserialize_foreign foreign accepted
    exact ⟨observed.lamports, record, monotone⟩

/-- Authoritative account identity is supplied by the runtime account table;
programs mutate its contents, not its database key. -/
def writeAccount (c : Chain) (key : Pubkey) (a : ChainAcct) : Chain :=
  { c with
    accts := fun k => if k == key then some { a with key := key } else c.accts k
    keysConsistent := by
      intro k account lookup
      split at lookup
      · rename_i equal
        cases lookup
        simpa using (beq_iff_eq.mp equal).symm
      · exact c.keysConsistent _ _ lookup }

@[simp] theorem writeAccount_same (c : Chain) (key : Pubkey) (a : ChainAcct) :
    (writeAccount c key a).accts key = some { a with key := key } := by simp [writeAccount]

@[simp] theorem writeAccount_other (c : Chain) (key other : Pubkey) (a : ChainAcct) (different : other ≠ key) :
    (writeAccount c key a).accts other = c.accts other := by simp [writeAccount, different]

/-- A successful operation on any account preserves every existing foreign
account's owner/data/executable flag and cannot debit it. -/
theorem chain_effect
    {budget : Nat → Nat → Bool} {rentExempt : ChainAcct → Bool}
    {program key tracked : Pubkey} {writable : Bool} {operation : Operation}
    {c : Chain} {old next : ChainAcct}
    (present : c.accts tracked = some old) (foreign : old.owner ≠ program)
    (accepted : execute budget rentExempt program writable operation (c.acctOrEmpty key) = some next) :
    ∃ balance, (writeAccount c key next).accts tracked = some { old with lamports := balance } ∧
      old.lamports.toNat ≤ balance.toNat := by
  by_cases same : tracked = key
  · subst key
    have original : c.acctOrEmpty tracked = old := by simp [Chain.acctOrEmpty, present]
    rw [original] at accepted
    obtain ⟨balance, record, monotone⟩ := foreign_effect foreign accepted
    have identity := c.keysConsistent tracked old present
    refine ⟨balance, ?_, monotone⟩
    rw [writeAccount_same, record, ← identity]
  · exact ⟨old.lamports, by rw [writeAccount_other _ _ _ _ same]; exact present, Nat.le_refl _⟩

/-- The guarded operation relation admits actual foreign-account credits;
its preservation theorem is not based on an impossible admission predicate. -/
theorem credit_admitted (budget : Nat → Nat → Bool) (rentExempt : ChainAcct → Bool)
    (program : Pubkey) (a : ChainAcct) (value : UInt64)
    (nondecreasing : a.lamports.toNat ≤ value.toNat) :
    execute budget rentExempt program true (.lamports value) a = some { a with lamports := value } := by
  have noDebit : ¬ value < a.lamports := by
    simpa only [UInt64.lt_iff_toNat_lt, Nat.not_lt] using nondecreasing
  simp [execute, setLamports, noDebit]

end VaultV1.Proofs.AgaveCallerOperations
