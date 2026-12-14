import VaultV1.Proofs.SquadsAddresses
import VaultV1.Proofs.CreateDerivation
import LeanSVM.Verify.CryptoPda

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.CreationWitnessKeys

/-! Concrete cryptographic inputs for a creation non-vacuity witness. These
lemmas check finite key/address constants only; they do not evaluate a handler
as a substitute for the universal symbolic execution theorems. All three member
keys are test-only Ed25519 public keys from seeds of 32 repeated bytes 2, 1, 3,
in lexicographic public-key order. No production key material is used. -/

def programBytes : List UInt8 := 85 :: List.replicate 31 0
def createKeyBytes : List UInt8 := 86 :: List.replicate 31 0
def keyABytes : List UInt8 :=
  [129,57,119,14,168,125,23,95,86,163,84,102,195,76,126,204,
   203,141,138,145,180,238,55,162,93,246,15,91,143,201,179,148]
def keyBBytes : List UInt8 :=
  [138,136,227,221,116,9,241,149,253,82,219,45,60,186,93,114,
   202,103,9,191,29,148,18,27,243,116,136,1,180,15,111,92]
def keyCBytes : List UInt8 :=
  [237,73,40,198,40,209,194,198,234,233,3,56,144,89,149,97,
   41,89,39,58,92,99,249,54,54,193,70,20,172,135,55,209]
def multisigBytes : List UInt8 :=
  [182,48,68,228,147,163,168,58,121,81,252,125,48,201,190,46,
   174,164,192,96,105,156,198,66,218,15,92,185,149,198,60,152]
def custodyBytes : List UInt8 :=
  [175,176,127,135,24,139,242,198,45,233,123,249,23,2,147,1,
   229,38,245,22,138,124,146,247,241,24,88,248,78,156,35,24]
def vaultBytes : List UInt8 :=
  [198,103,32,172,210,54,8,224,89,148,221,46,227,227,141,99,
   195,56,71,61,108,154,247,146,215,177,12,10,90,197,115,3]

/-- The SDK's kernel-efficient SHA implementation is proved equal to the runtime
hash for every input; this search therefore preserves actual canonical bumps. -/
def fastSearch (seeds program : List UInt8) : Nat → Option (List UInt8 × UInt8)
  | 0 => none
  | n + 1 =>
    let bump := UInt8.ofNat (n + 1)
    let digest := sha256 (seeds ++ [bump] ++ program ++ pdaMarkerBytes)
    if Ed25519.isOffCurveBytes digest then some (digest, bump)
    else fastSearch seeds program n

theorem search_eq (seeds program : List UInt8) (n : Nat) :
    tryFindPdaLoop seeds program n = fastSearch seeds program n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tryFindPdaLoop fastSearch
    dsimp only
    rw [← sha256_eq_leanSvm_hash, ih]

theorem multisig_canonical :
    tryFindPda (SquadsAddresses.namespaceBytes ++ SquadsAddresses.namespaceBytes ++ createKeyBytes)
      SquadsAddresses.programBytes = some (multisigBytes, 251) := by
  rw [tryFindPda, search_eq]
  decide

theorem custody_canonical :
    tryFindPda (SquadsAddresses.namespaceBytes ++ multisigBytes ++ SquadsAddresses.vaultLabelBytes ++ [0])
      SquadsAddresses.programBytes = some (custodyBytes, 255) := by
  rw [tryFindPda, search_eq]
  decide

theorem vault_canonical :
    tryFindPda (Create.namespaceBytes ++ custodyBytes) programBytes = some (vaultBytes, 255) := by
  rw [tryFindPda, search_eq]
  decide

theorem keyA_on_curve : Ed25519.isOnCurveBytes keyABytes = true := by decide
theorem keyB_on_curve : Ed25519.isOnCurveBytes keyBBytes = true := by decide
theorem keyC_on_curve : Ed25519.isOnCurveBytes keyCBytes = true := by decide

end VaultV1.Proofs.CreationWitnessKeys
