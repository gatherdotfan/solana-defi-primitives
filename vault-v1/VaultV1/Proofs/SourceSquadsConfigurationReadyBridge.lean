import VaultV1.Proofs.SourceSquadsConfigurationCompleteSource
import VaultV1.Proofs.SourceSquadsInitialization
import VaultV1.Proofs.SourceCreationAdmission
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationReadyBridge

/-- The accepted configuration source state supplies every live value consumed
by the actual Squads address checks and the vault initializer. -/
theorem ready (s pre : SvmState) (ix multisig workspace custody vault keyA keyB keyC system instructions programId : Ptr)
    (env captured next : MonoEnv)
    (admission : SourceCreationAdmission.Ready env vault custody keyA keyB keyC system instructions programId)
    (post : SourceCreationAdmission.Post pre env keyA keyB keyC system instructions)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h6 : env.vars 6 = some (.scalar workspace))
    (h180 : env.vars 180 = some (.scalar 4))
    (h175 : env.vars 175 = some (.scalar 80))
    (h182 : env.vars 182 = some (.scalar 88))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (capturedFrame : ∀ v, v < 290 → captured.vars v = env.vars v)
    (h302 : next.vars 302 = some (.scalar 5))
    (h336 : next.vars 336 = some (.scalar 32))
    (h348 : next.vars 348 = some .erased)
    (frame : ∀ v, v < 302 → next.vars v =
      (SourceSquadsConfigurationOwnerJoinAll.joined captured s ix multisig workspace).vars v) :
    SourceSquadsInitialization.Ready next (workspace + 24) workspace multisig custody vault
      keyA keyB keyC system programId
      (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127)
      (s.readU8 (ix + 1)) := by
  let joined := SourceSquadsConfigurationOwnerJoinAll.joined captured s ix multisig workspace
  have fields := SourceSquadsConfigurationTagJoin.fields captured
    (.scalar 72) (.scalar (multisig + 88)) (.scalar 0xf5a36cb6fb7efc2e)
    (.scalar (workspace + 24)) .erased (.scalar 0x6823e247cec48106)
    (.scalar (s.readU64 (multisig + 80))) (.scalar 0xa8b79cacd468bf2f)
    (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1))
    (.scalar 0x09af87c85e55b1b8)
    (.scalar (if s.readU8 (multisig + 88 + 94) = 0 then 95 else 127))
  change joined.vars 291 = _ ∧ joined.vars 292 = _ ∧ joined.vars 293 = _ ∧
    joined.vars 294 = _ ∧ joined.vars 295 = _ ∧ joined.vars 296 = _ ∧
    joined.vars 297 = _ ∧ joined.vars 298 = _ ∧ joined.vars 299 = _ ∧
    joined.vars 300 = _ ∧ joined.vars 301 = _ ∧ joined.jps = _ ∧ _ at fields
  rcases fields with ⟨f291,f292,f293,f294,_,f296,_,f298,f299,f300,f301,_,low⟩
  have old (v : Nat) (hv : v < 290) : next.vars v = env.vars v :=
    (frame v (Nat.lt_trans hv (by decide))).trans
      ((low v (Nat.lt_trans hv (by decide))).trans (capturedFrame v hv))
  have field (v : Nat) (hv : v < 302) : next.vars v = joined.vars v := frame v hv
  constructor
  · constructor
    · exact h348
    · exact (old 39 (by decide)).trans admission.h39
    · exact (old 42 (by decide)).trans h42
    · exact (old 6 (by decide)).trans h6
    · exact (old 73 (by decide)).trans admission.h73
    · exact (old 72 (by decide)).trans admission.h72
    · exact (old 273 (by decide)).trans post.h273
    · exact (old 278 (by decide)).trans post.h278
    · exact (old 180 (by decide)).trans h180
    · exact (old 19 (by decide)).trans admission.h19
    · exact (old 11 (by decide)).trans admission.h11
    · exact (old 161 (by decide)).trans h161
    · exact (old 168 (by decide)).trans h168
    · exact (old 284 (by decide)).trans post.h284
    · exact h336
    · exact h302
    · exact (field 292 (by decide)).trans f292
    · exact (field 294 (by decide)).trans f294
    · exact (field 296 (by decide)).trans f296
    · exact (field 300 (by decide)).trans f300
    · exact (field 293 (by decide)).trans f293
    · exact (field 298 (by decide)).trans f298
    · exact (field 299 (by decide)).trans (by simpa only [svmState_readU8_eq_loadBytes] using f299)
    · exact (field 301 (by decide)).trans f301
  · exact (old 182 (by decide)).trans h182
  · exact (old 103 (by decide)).trans admission.h103
  · exact (old 106 (by decide)).trans admission.h106
  · exact (old 12 (by decide)).trans admission.h12
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset] using (old 257 (by decide)).trans post.h257
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset, UInt64.add_assoc] using (old 261 (by decide)).trans post.h261
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset, UInt64.add_assoc] using (old 265 (by decide)).trans post.h265
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset, UInt64.add_assoc] using (old 269 (by decide)).trans post.h269
  · exact (old 26 (by decide)).trans admission.h26
  · exact (old 289 (by decide)).trans post.h289
  · exact (old 175 (by decide)).trans h175
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset] using (old 132 (by decide)).trans post.h132
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset] using (old 133 (by decide)).trans post.h133
  · exact (field 291 (by decide)).trans f291
  · simpa only [AccountView.keyPtr, ABI.accKeyOffset] using (old 137 (by decide)).trans post.h137

end VaultV1.Proofs.SourceSquadsConfigurationReadyBridge
