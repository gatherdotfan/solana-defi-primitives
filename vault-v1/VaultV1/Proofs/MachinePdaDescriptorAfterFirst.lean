import VaultV1.Proofs.MachinePdaLocalPointerWords
import VaultV1.Proofs.MachinePdaLocalLengths
import VaultV1.Proofs.MachinePdaDescriptorCarry
import VaultV1.Proofs.MachinePdaCpiArgs

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaDescriptorAfterFirst
open ArtifactMachine

/-- The first Squads PDA host call preserves the two namespace descriptor
words, for any normal return code and any digest/bump it writes. -/
theorem namespace_words_after_first {x : LowerObservation.Input}
    {f fc depth saved ir env dst rest rv post env'}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env)
    (run : solanaSyscallSem.call "sol_try_find_program_address"
      (evalCallArgs ir #[503,323,445,505,501]) ir.mem env =
        some (rv,post,env')) :
    loadBytes post (x.initStackSp - 368) .b8 = x.initStackSp - 392 ∧
    loadBytes post (x.initStackSp - 360) .b8 = 8 := by
  have args := MachinePdaCpiArgs.reached_multisig_args reach
  rw [args] at run
  have preserve0 := MachinePdaDescriptorCarry.squads_descriptor_word_preserved
    x.initStackSp (x.initStackSp - 368) 3 (x.initStackSp - 424)
    room ir.mem env rv post env' run 0 (by decide)
  have preserve8 := MachinePdaDescriptorCarry.squads_descriptor_word_preserved
    x.initStackSp (x.initStackSp - 368) 3 (x.initStackSp - 424)
    room ir.mem env rv post env' run 8 (by decide)
  have pointer := MachinePdaLocalPointerWords.multisig_namespace_word reach
  have length := MachinePdaLocalLengths.reached_site
    MachinePdaLocalLengths.multisig_namespace_length reach
  have address : x.initStackSp - 368 + UInt64.ofNat 8 = x.initStackSp - 360 := by
    simp only [UInt64.reduceOfNat, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  constructor
  · have base0 : x.initStackSp - 368 + UInt64.ofNat 0 = x.initStackSp - 368 := by
      simp
    rw [base0] at preserve0
    exact preserve0.trans pointer
  · rw [address] at preserve8
    have length' : loadBytes ir.mem (x.initStackSp - 360) .b8 = 8 := by
      simpa only [show signExt16 (-360) = -(360 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using length
    exact preserve8.trans length'

end VaultV1.Proofs.MachinePdaDescriptorAfterFirst
