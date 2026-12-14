import VaultV1.Proofs.AgaveCallerOperations
import VaultV1.Proofs.GeneralVaultTrace
import LeanSVM.Verify.CryptoPda

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.AgaveNestedTrace
open GeneralVaultTrace

private theorem read_present {chain : Chain} {key : Pubkey} {account : ChainAcct}
    (lookup : chain.accts key = some account) : chain.acctOrEmpty key = account := by
  simp [Chain.acctOrEmpty, lookup]

/-! Authoritative account-runtime coverage for arbitrary compositions of caller
continuations, fallback operations, actual Vault calls and enclosing rollback.
Foreign effects are checked setter operations, not assumed ownerRule facts.

This is a runtime abstraction. A proof that every Agave bytecode/syscall trace
refines these edges, including call-stack/privilege translation and feature
activation, remains external. Fresh callee serialization here is from the
AUTHORITATIVE account database, not reserialization of the caller VM between CPIs.
The lower-level same-VM and readback bridges remain separate checked modules. -/

/-- Signer provenance may originate in a verified transaction or actual SDK PDA
seed verification, and may be inherited through any number of callers. -/
inductive Signer (transactionSigners : List Pubkey) : Pubkey → Prop where
  | transaction {key : Pubkey} (member : key ∈ transactionSigners) : Signer transactionSigners key
  | pda {mem : Ptr → UInt8} {callerProgram : List UInt8} {key seeds count : Ptr}
      (verified : cpiSignedBySeeds mem callerProgram key seeds count = true) :
      Signer transactionSigners (memReadPubkey mem key)
  | inherited {key : Pubkey} (source : Signer transactionSigners key) : Signer transactionSigners key

/-- PDA signing and inheritance cannot fabricate an ordinary transaction key. -/
theorem ordinary_signer {transactionSigners : List Pubkey} {key : Pubkey}
    (source : Signer transactionSigners key) (ordinary : ¬ ConcreteIsOffCurvePda key) :
    key ∈ transactionSigners := by
  induction source with
  | transaction member => exact member
  | pda verified => exact False.elim (ordinary (cpiSignedBySeeds_implies_offCurve verified))
  | inherited _ ih => exact ih ordinary

inductive Edge (program vault : Pubkey) (transactionSigners : List Pubkey) :
    Chain → Chain → Nat → Nat → Prop where
  | invocation {c : Chain} (metas : List TxAccMeta) (effectiveSigners : List Pubkey) (ix : ByteArray)
      (bounds : AgaveTxBounds c metas effectiveSigners ix)
      (signerSources : ∀ key ∈ effectiveSigners, Signer transactionSigners key) :
      Edge program vault transactionSigners c
        (executeChainTxn c program entrypoint metas effectiveSigners ix)
        (debit c (executeChainTxn c program entrypoint metas effectiveSigners ix) vault)
        (credit c (executeChainTxn c program entrypoint metas effectiveSigners ix) vault)
  | continuation {c : Chain} {next : ChainAcct}
      (caller key : Pubkey) (different : caller ≠ program) (writable : Bool)
      (budget : Nat → Nat → Bool) (rentExempt : ChainAcct → Bool)
      (operation : AgaveCallerOperations.Operation)
      (accepted : AgaveCallerOperations.execute budget rentExempt caller writable operation (c.acctOrEmpty key) = some next) :
      Edge program vault transactionSigners c (AgaveCallerOperations.writeAccount c key next)
        0 (credit c (AgaveCallerOperations.writeAccount c key next) vault)

/-- Every account-runtime edge preserves immutable Vault fields and accounts for
all movement. A debit is linked to an original transaction signer, even when
calls carry inherited PDA signers as well. -/
theorem edge_effect {program vault : Pubkey} {transactionSigners : List Pubkey}
    {c c' : Chain} {spent credited : Nat} {old : ChainAcct}
    (edge : Edge program vault transactionSigners c c' spent credited)
    (present : c.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey old.data key → ¬ ConcreteIsOffCurvePda key) :
    ∃ updated, c'.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      updated.lamports.toNat + spent = old.lamports.toNat + credited ∧
      (0 < spent → ∃ key ∈ transactionSigners, WithdrawalAuthorization.OriginalKey old.data key) := by
  cases edge with
  | invocation metas signers ix bounds sources =>
    obtain ⟨updated, lookup, ownerSame, dataSame, executable, nonzero, authorized⟩ :=
      PublicVaultInvariant.effect (program := program) bounds present nonempty positive
    have original : c.acctOrEmpty vault = old := by simp [Chain.acctOrEmpty, present]
    have final : (executeChainTxn c program entrypoint metas signers ix).acctOrEmpty vault = updated := by
      simp [Chain.acctOrEmpty, lookup]
    refine ⟨updated, lookup, ownerSame, dataSame, executable, nonzero, ?_, ?_⟩
    · simp only [debit, credit, WithdrawalTrace.vaultBalance, original, final]
      omega
    · intro debited
      simp only [debit, WithdrawalTrace.vaultBalance, original, final] at debited
      obtain ⟨key, signed, originalKey⟩ := authorized (by omega)
      exact ⟨key, ordinary_signer (sources key signed) (ordinary key originalKey), originalKey⟩
  | continuation caller key different writable budget rentExempt operation accepted =>
    obtain ⟨balance, lookup, nondecreasing⟩ := AgaveCallerOperations.chain_effect present
      (by rw [owner]; exact different.symm) accepted
    have original : c.acctOrEmpty vault = old := by simp [Chain.acctOrEmpty, present]
    have final := read_present lookup
    refine ⟨{ old with lamports := balance }, lookup, rfl, rfl, rfl, by change 0 < balance.toNat; omega, ?_, ?_⟩
    · simp only [credit, WithdrawalTrace.vaultBalance, original, final]
      omega
    · omega

/-- Nesting/continuation grouping is represented by composition; every accepted
edge is still a real Vault execution or a guarded authoritative setter. An
abort discards the ENTIRE tentative enclosing scope, including earlier CPIs. -/
inductive Trace (program vault : Pubkey) (transactionSigners : List Pubkey) :
    Chain → Chain → Nat → Nat → Prop where
  | nil (c : Chain) : Trace program vault transactionSigners c c 0 0
  | edge {c c' : Chain} {spent credited : Nat}
      (step : Edge program vault transactionSigners c c' spent credited) :
      Trace program vault transactionSigners c c' spent credited
  | sequence {c m t : Chain} {spent₁ credited₁ spent₂ credited₂ : Nat}
      (prior : Trace program vault transactionSigners c m spent₁ credited₁)
      (continuation : Trace program vault transactionSigners m t spent₂ credited₂) :
      Trace program vault transactionSigners c t (spent₁ + spent₂) (credited₁ + credited₂)
  | abort {c tentative : Chain} {spent credited : Nat}
      (discarded : Trace program vault transactionSigners c tentative spent credited) :
      Trace program vault transactionSigners c c 0 0

/-- Arbitrary nesting and fallback composition in this authoritative runtime
model preserves the complete initialized Vault, exact effective accounting and
original transaction authority. Enclosing rollback cancels all tentative effects. -/
theorem preserves {program vault : Pubkey} {transactionSigners : List Pubkey}
    {c c' : Chain} {spent credited : Nat} {old : ChainAcct}
    (trace : Trace program vault transactionSigners c c' spent credited)
    (present : c.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey old.data key → ¬ ConcreteIsOffCurvePda key) :
    ∃ updated, c'.accts vault = some updated ∧ updated.owner = old.owner ∧
      updated.data = old.data ∧ updated.executable = old.executable ∧
      0 < updated.lamports.toNat ∧
      updated.lamports.toNat + spent = old.lamports.toNat + credited ∧
      (0 < spent → ∃ key ∈ transactionSigners, WithdrawalAuthorization.OriginalKey old.data key) := by
  induction trace generalizing old with
  | nil => exact ⟨old, present, rfl, rfl, rfl, positive, by omega, by omega⟩
  | edge step => exact edge_effect step present owner nonempty positive ordinary
  | @sequence start middleState finalState spent₁ credited₁ spent₂ credited₂ prior continuation ih₁ ih₂ =>
    obtain ⟨middle, lookup₁, owner₁, data₁, exec₁, positive₁, ledger₁, auth₁⟩ := ih₁ present owner nonempty positive ordinary
    have ordinaryMiddle : ∀ key, WithdrawalAuthorization.OriginalKey middle.data key → ¬ ConcreteIsOffCurvePda key := by
      simpa only [data₁] using ordinary
    obtain ⟨updated, lookup₂, owner₂, data₂, exec₂, positive₂, ledger₂, auth₂⟩ :=
      ih₂ lookup₁ (owner₁.trans owner) (by rwa [data₁]) positive₁ ordinaryMiddle
    refine ⟨updated, lookup₂, owner₂.trans owner₁, data₂.trans data₁, exec₂.trans exec₁, positive₂,
      by omega, ?_⟩
    intro debited
    by_cases first : 0 < spent₁
    · exact auth₁ first
    · have second := auth₂ (by omega)
      simpa only [data₁] using second
  | abort => exact ⟨old, present, rfl, rfl, rfl, positive, by omega, by omega⟩

/-- Without an original transaction signature, every accepted nested runtime
composition can only preserve or credit this Vault; PDA signer chains cannot
authorize a debit. -/
theorem no_original_signer_no_debit {program vault : Pubkey} {transactionSigners : List Pubkey}
    {c c' : Chain} {spent credited : Nat} {old : ChainAcct}
    (trace : Trace program vault transactionSigners c c' spent credited)
    (present : c.accts vault = some old) (owner : old.owner = program)
    (nonempty : old.data.size ≠ 0) (positive : 0 < old.lamports.toNat)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey old.data key → ¬ ConcreteIsOffCurvePda key)
    (absent : ∀ key ∈ transactionSigners, ¬ WithdrawalAuthorization.OriginalKey old.data key) :
    spent = 0 ∧ old.lamports.toNat ≤ (c'.acctOrEmpty vault).lamports.toNat := by
  obtain ⟨updated, lookup, _, _, _, _, ledger, authorized⟩ :=
    preserves trace present owner nonempty positive ordinary
  have zero : spent = 0 := by
    by_cases nonzero : 0 < spent
    · obtain ⟨key, signed, original⟩ := authorized nonzero
      exact False.elim (absent key signed original)
    · omega
  rw [read_present lookup]
  exact ⟨zero, by omega⟩

/-- Every bounded real Vault invocation has an edge when its effective signers
are the transaction signers. This constructor does not assume handler success. -/
theorem actual_call_trace (program vault : Pubkey) (transactionSigners : List Pubkey)
    (c : Chain) (metas : List TxAccMeta) (ix : ByteArray)
    (bounds : AgaveTxBounds c metas transactionSigners ix) :
    Trace program vault transactionSigners c
      (executeChainTxn c program entrypoint metas transactionSigners ix)
      (debit c (executeChainTxn c program entrypoint metas transactionSigners ix) vault)
      (credit c (executeChainTxn c program entrypoint metas transactionSigners ix) vault) :=
  .edge (.invocation metas transactionSigners ix bounds (fun _ member => .transaction member))

end VaultV1.Proofs.AgaveNestedTrace
