import LeanSVM.Verify.InputCpiSpecs

/-!
# Explicit runtime and deployment boundary

This module introduces no axioms. The Vault theorems use the following named
runtime facts as premises; they must not be confused with proved Vault behavior.

* `LeanSVM.Verify.ValidSerializedInput`: Solana serializes authenticated account
  slots and instruction bytes. This predicate proves geometry, not signature
  authenticity or historical account provenance by itself.
* `WithdrawalGeometry` below: the runtime places scratch below account memory,
  aligned and with room for the 448-byte shared workspace. Creation has additional explicit
  buffer spans and CPI geometry in its own theorem statements.
* The persistent-state serializer defaults its source scratch cursor to
  `STACK_MEM_HI`; this convenience is not an assertion about the loaded machine
  entry frame. Machine composition must use an authentic entry frame pointer
  and relate the source input to it explicitly. Static frame geometry does not
  establish every reached IR memory access.
* Runtime signer flags and the authentic Instructions sysvar come from the
  transaction processor's verified signatures and CPI signer rules. A key/bit
  equality theorem alone is not a proof of Ed25519 verification.
  Inbound CPI authorization uses the exact pinned caller-slot privilege mapping;
  the model's fallback to caller-controlled header bytes is not treated as an
  authenticated transaction-signature source. The original stored keys must be
  ordinary on-curve keys for the no-PDA-forgery bridge.
* Account ownership and writable privileges are enforced by Solana; transactions
  roll back on error. Source withdrawal failure framing is proved even before
  rollback. Persistent traces must explicitly use these runtime rules.
* PDA derivation uses the modeled SHA-256/off-curve syscall. No global hash/PDA
  injectivity is assumed. Canonical same-seed identity is deterministic; any
  stronger collision-resistance claim must have a finite, named hypothesis.
* The modeled native System Allocate/Assign execution and writeback are proved.
  Agreement with Solana's external native processor remains a runtime boundary;
  arbitrary host callback equations are not proof of that deployed processor.
* The Squads program ID and current schema are pinned. Squads spending after
  receipt, historical approvals, upgrades, and wallet policy are external.
* An immutable production deployment requires its upgrade authority to be
  irrevocably removed. No deployment exists from this work, so that fact has not
  been asserted or verified.
* Exit liveness requires supported current rent parameters, an adequate balance,
  destination arithmetic capacity, and transaction inclusion. Unsupported future
  rent policies can strand an immutable old deployment.

Source-to-ELF refinement is an outstanding proof obligation, never an assumption
used to declare the program verified.
-/

namespace VaultV1

/-- Runtime memory geometry used by the actual withdrawal proof. No desired
balance, authority, destination, or preservation conclusion is included. -/
structure WithdrawalGeometry (s : LeanSVM.SvmState) : Prop where
  room : 448 < s.stackSp.toNat
  belowAccounts : s.stackSp.toNat < LeanSVM.ACC_MEM_LO.toNat
  aligned : s.stackSp.toNat % 8 = 0

end VaultV1
