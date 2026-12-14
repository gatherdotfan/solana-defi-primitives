import VaultV1.Proofs.Withdrawal
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CryptoPda

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.InboundSigner

/-!
One-hop signer propagation through the SDK's real CPI callee marshaler. Ordinary
on-curve original keys cannot gain signer privilege from invoke_signed seeds.
Transaction-list membership additionally requires an authenticated caller-slot
binding. Arbitrary nested-call composition and the signature verifier are not
proved by these pointwise lemmas.
-/

/-- The SDK's merged callee signer flag for an on-curve key must be inherited
from the caller. Caller-mutable SolAccountInfo signer bytes are irrelevant. -/
theorem ordinary_meta_signer_inherited {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo}
    (ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr))
    (signed : cpiMetaAllowsSign mem inv info = true) :
    (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 = true := by
  unfold cpiMetaAllowsSign at signed
  split at signed
  · cases signed
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at signed
    rcases signed.1 with inherited | seeds
    · exact inherited
    · exact False.elim (ordinary (cpiSignedBySeeds_implies_offCurve seeds))

/-- Exact first-slot signer serialization, with the original caller key derived
from real resolved CPI account descriptors. The first slot cannot be a duplicate. -/
theorem marshaled_first_signer {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest)) :
    cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accIsSignerOffset) =
      (if cpiMetaAllowsSign mem inv info then 1 else 0) := by
  have layout := marshalCpiCalleeState_valid_input marshaled
  have count : 0 < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length resolved]
    exact Nat.zero_lt_succ _
  have slot := layout.slotsValid 0 count
  have first : (cpiCalleeAccSpecs mem inv)[0]'count = cpiCalleeAccSpec mem inv info := by
    simp only [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux,
      List.reverse_nil, findKeyIdx, List.getElem_cons_zero]
  rw [first] at slot
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false] at slot
  exact slot.2.1

/-- A signer bit read from the actual CPI callee input for an ordinary first
account implies the SDK-computed caller signer privilege for that account.
Its fallback header path is not a proof of runtime authenticity; the pinned
transaction-slot theorem below supplies that explicit provenance boundary. -/
theorem marshaled_ordinary_signer_inherited
    {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest))
    (ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr))
    (signed : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accIsSignerOffset) ≠ 0) :
    (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 = true := by
  have byte := marshaled_first_signer marshaled resolved
  rw [byte] at signed
  have effective : cpiMetaAllowsSign mem inv info = true := by
    cases flag : cpiMetaAllowsSign mem inv info
    · simp only [flag, Bool.false_eq_true, ite_false] at signed
      exact False.elim (signed rfl)
    · rfl
  exact ordinary_meta_signer_inherited ordinary effective

/-- Authentic transaction signer-list provenance is a separate runtime input.
Given its exact pinned slot mapping, actual callee signer authorization implies
membership in that list, independent of supplied PDA seeds. -/
theorem marshaled_ordinary_transaction_signer
    {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    {transactionSigners : List Pubkey} {writable : Bool}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest))
    (ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr))
    (pinned : inv.callerSlotPrivileges info.lamportsPtr =
      some (decide (memReadPubkey mem info.keyPtr ∈ transactionSigners), writable))
    (signed : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accIsSignerOffset) ≠ 0) :
    memReadPubkey mem info.keyPtr ∈ transactionSigners := by
  have inherited := marshaled_ordinary_signer_inherited marshaled resolved ordinary signed
  simpa only [cpiCallerPrivileges, pinned, decide_eq_true_eq] using inherited

/-- A successful real Vault withdrawal from a marshaled CPI input must have
inherited its ordinary authority's signer privilege. This uses the actual
withdrawal validator, not a pre-assumed callee signer flag. -/
theorem withdrawal_ordinary_signer_inherited
    {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs post : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest))
    (ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr))
    (run : withdraw ACC_MEM_LO cs = .ok () post) :
    (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 = true := by
  have layout := marshalCpiCalleeState_valid_input marshaled
  obtain ⟨_, _, stack, _, _, _⟩ := marshalCpiCalleeStateWith_elim marshaled
  have facts := Withdrawal.successful layout
    (by rw [stack]; decide) (by rw [stack]; decide) (by rw [stack]; decide) run
  obtain ⟨_, _, _, conditions, _⟩ := facts
  exact marshaled_ordinary_signer_inherited marshaled resolved ordinary conditions.2.2.2.1

/-- Actual first-slot public-key serialization, used to bind inherited signer
provenance to the authority key checked by the Vault. -/
theorem marshaled_first_key {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest)) :
    readPubkey cs (AccountView.keyPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) =
      memReadPubkey mem info.keyPtr := by
  have layout := marshalCpiCalleeState_valid_input marshaled
  have count : 0 < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length resolved]
    exact Nat.zero_lt_succ _
  have slot := layout.slotsValid 0 count
  have first : (cpiCalleeAccSpecs mem inv)[0]'count = cpiCalleeAccSpec mem inv info := by
    simp only [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux,
      List.reverse_nil, findKeyIdx, List.getElem_cons_zero]
  rw [first] at slot
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false] at slot
  exact slot.2.2.2.2.1

/-- The actual withdrawal's original-key membership check supplies the on-curve
condition. With authentic caller-slot transaction provenance, a successful inbound
withdrawal therefore identifies a real transaction signer, even when arbitrary
PDA signer groups are supplied. Stored-key provenance remains the creation/trace
boundary; this theorem does not assume the desired authority is already signed. -/
theorem withdrawal_original_transaction_signer
    {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {cs post : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    {transactionSigners : List Pubkey} {writable : Bool}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest))
    (ordinaryKeys : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (readPubkey cs
        (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + off)))
    (pinned : inv.callerSlotPrivileges info.lamportsPtr =
      some (decide (memReadPubkey mem info.keyPtr ∈ transactionSigners), writable))
    (run : withdraw ACC_MEM_LO cs = .ok () post) :
    memReadPubkey mem info.keyPtr ∈ transactionSigners := by
  have layout := marshalCpiCalleeState_valid_input marshaled
  obtain ⟨_, _, stack, _, _, _⟩ := marshalCpiCalleeStateWith_elim marshaled
  obtain ⟨_, _, _, conditions, _⟩ := Withdrawal.successful layout
    (by rw [stack]; decide) (by rw [stack]; decide) (by rw [stack]; decide) run
  obtain ⟨_, _, _, signed, _, _, _, _, _, _, _, _, member⟩ := conditions
  have key := marshaled_first_key marshaled resolved
  have ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr) := by
    rw [← key]
    rcases member with a | b | c
    · rw [← a]
      exact ordinaryKeys keyAOff (Or.inl rfl)
    · rw [← b]
      exact ordinaryKeys keyBOff (Or.inr (Or.inl rfl))
    · rw [← c]
      exact ordinaryKeys keyCOff (Or.inr (Or.inr rfl))
  exact marshaled_ordinary_transaction_signer marshaled resolved ordinary pinned signed

/-- The signer bridge also applies to the actual linked full-handler callee
state, including Clock and Rent inherited through `mkCalleeState`. -/
theorem full_callee_withdrawal_original_transaction_signer
    {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {caller cs post : SvmState} {info : CpiAccountInfo} {rest : List CpiAccountInfo}
    {transactionSigners : List Pubkey} {writable : Bool}
    (marshaled : marshalCpiCalleeStateWith program mem inv inner = some cs)
    (resolved : resolveCpiInfos mem inv = some (info :: rest))
    (ordinaryKeys : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (readPubkey (mkCalleeState caller cs)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + off)))
    (pinned : inv.callerSlotPrivileges info.lamportsPtr =
      some (decide (memReadPubkey mem info.keyPtr ∈ transactionSigners), writable))
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    memReadPubkey mem info.keyPtr ∈ transactionSigners := by
  have originalLayout := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨originalLayout.aboveAccLo, originalLayout.noWrap, originalLayout.lenLt64,
      originalLayout.numAccsEq, originalLayout.slotsValid, originalLayout.ixLenEq⟩
  obtain ⟨_, _, stack, _, _, _⟩ := marshalCpiCalleeStateWith_elim marshaled
  obtain ⟨_, _, _, conditions, _⟩ := Withdrawal.successful layout
    (by change _ < cs.stackSp.toNat; rw [stack]; decide) (by change cs.stackSp.toNat < _; rw [stack]; decide) (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  obtain ⟨_, _, _, signed, _, _, _, _, _, _, _, _, member⟩ := conditions
  have key : readPubkey (mkCalleeState caller cs)
      (AccountView.keyPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) =
      memReadPubkey mem info.keyPtr := marshaled_first_key (cs := cs) marshaled resolved
  have ordinary : ¬ ConcreteIsOffCurvePda (memReadPubkey mem info.keyPtr) := by
    rw [← key]
    rcases member with a | b | c
    · rw [← a]
      exact ordinaryKeys keyAOff (Or.inl rfl)
    · rw [← b]
      exact ordinaryKeys keyBOff (Or.inr (Or.inl rfl))
    · rw [← c]
      exact ordinaryKeys keyCOff (Or.inr (Or.inr rfl))
  exact marshaled_ordinary_transaction_signer marshaled resolved ordinary pinned signed

end VaultV1.Proofs.InboundSigner
