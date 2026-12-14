import VaultV1.Proofs.SourceSquadsAddresses
import VaultV1.Proofs.SourceInitializationComplete
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsInitialization

def action (buf workspace multisig custody vault keyA keyB keyC system programId bumpOff : Ptr)
    (index : UInt8) : SolanaM Unit := do
  Squads.validateAddressesAt buf multisig custody index bumpOff
  initializeVaultAt (workspace + 184) vault custody keyA keyB keyC system programId

structure Ready (env : MonoEnv) (buf workspace multisig custody vault keyA keyB keyC system programId bumpOff : Ptr)
    (index : UInt8) : Prop where
  address : SourceSquadsAddresses.Ready env buf multisig custody bumpOff workspace index
  h182 : env.vars 182 = some (.scalar (88))
  h103 : env.vars 103 = some (.scalar (2))
  h106 : env.vars 106 = some (.scalar (programId))
  h12 : env.vars 12 = some (.scalar (vault))
  h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system))
  h261 : env.vars 261 = some (.scalar (AccountView.keyPtr system + 8))
  h265 : env.vars 265 = some (.scalar (AccountView.keyPtr system + 16))
  h269 : env.vars 269 = some (.scalar (AccountView.keyPtr system + 24))
  h26 : env.vars 26 = some (.scalar (1))
  h289 : env.vars 289 = some (.scalar (Err.illegalOwner))
  h175 : env.vars 175 = some (.scalar (80))
  h132 : env.vars 132 = some (.scalar (AccountView.keyPtr keyA))
  h133 : env.vars 133 = some (.scalar (AccountView.keyPtr keyB))
  h291 : env.vars 291 = some (.scalar (72))
  h137 : env.vars 137 = some (.scalar (AccountView.keyPtr keyC))

/-- Address validation and the entire real initializer compose for all outcomes,
with exact source normal return or native abort and no accepted-state premise. -/
theorem all_outcomes (s : SvmState) (buf workspace sp multisig custody vault keyA keyB keyC system programId bumpOff : Ptr)
    (index : UInt8) (env : MonoEnv)
    (ready : Ready env buf workspace multisig custody vault keyA keyB keyC system programId bumpOff index) :
    SourceCreationOutcome.Relates (action buf workspace multisig custody vault keyA keyB keyC system programId bumpOff index)
      s ArtifactFrontier.code_684 env sp := by
  rcases SourceSquadsAddresses.all_outcomes s buf sp multisig custody bumpOff workspace index env ready.address
    with accepted | rejected
  · obtain ⟨t,next,run,trace,n56,seedsError,key,unit,offset,buffer,old,joins⟩ := accepted
    have initializer : SourceInitializationComplete.Ready next (workspace + 184) system vault custody keyA keyB keyC programId := by
      constructor
      · exact unit
      · exact buffer
      · exact (old 11 (by decide)).trans ready.address.h11
      · exact n56
      · exact (old 182 (by decide)).trans ready.h182
      · exact key
      · exact (old 161 (by decide)).trans ready.address.h161
      · exact (old 168 (by decide)).trans ready.address.h168
      · exact (old 336 (by decide)).trans ready.address.h336
      · exact (old 103 (by decide)).trans ready.h103
      · exact (old 106 (by decide)).trans ready.h106
      · exact (old 273 (by decide)).trans ready.address.h273
      · exact (old 12 (by decide)).trans ready.h12
      · exact (old 284 (by decide)).trans ready.address.h284
      · exact (old 19 (by decide)).trans ready.address.h19
      · exact seedsError
      · exact (old 257 (by decide)).trans ready.h257
      · exact (old 261 (by decide)).trans ready.h261
      · exact (old 265 (by decide)).trans ready.h265
      · exact (old 269 (by decide)).trans ready.h269
      · exact (old 278 (by decide)).trans ready.address.h278
      · exact (old 180 (by decide)).trans ready.address.h180
      · exact (old 26 (by decide)).trans ready.h26
      · exact (old 289 (by decide)).trans ready.h289
      · exact (old 175 (by decide)).trans ready.h175
      · exact (old 72 (by decide)).trans ready.address.h72
      · exact (old 132 (by decide)).trans ready.h132
      · exact (old 133 (by decide)).trans ready.h133
      · exact (old 291 (by decide)).trans ready.h291
      · exact (old 137 (by decide)).trans ready.h137
    have equation : action buf workspace multisig custody vault keyA keyB keyC system programId bumpOff index s =
        initializeVaultAt (workspace + 184) vault custody keyA keyB keyC system programId t := by
      simp only [action,Bind.bind,SolanaM.bind,run]
    exact SourceCreationOutcome.prepend _ _ s t _ _ env next sp equation trace
      (SourceInitializationComplete.all_outcomes t (workspace + 184) sp system vault custody keyA keyB keyC programId next initializer)
  · obtain ⟨error,t,run,trace⟩ := rejected
    have equation : action buf workspace multisig custody vault keyA keyB keyC system programId bumpOff index s =
        .err error t := by
      simp only [action,Bind.bind,SolanaM.bind,run]
    rcases trace with normal | abort
    · apply Or.inl
      change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
      simpa only [SolanaM.runEntry,equation] using normal
    · exact Or.inr ⟨error,t,equation,abort⟩

end VaultV1.Proofs.SourceSquadsInitialization
