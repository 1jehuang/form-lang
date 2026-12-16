import FormLang.Architecture.ServiceResidentOuterSegment
import FormLang.Architecture.ServiceResidentOuterPost
import FormLang.Architecture.ServiceResidentOuterExpiry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)
open ServiceResidentWipe.Scrub (Text Site direct_link expiration expired_ready)

/-- In the fixed resident projection, retain the selected debit and carry the
exterior trace through failure. Only the restored view is certified. -/
theorem Selected.timed {mem f nonce x e ram p rs} (sel : Selected mem f nonce x e)
    (tr : Trace ram p (bytes x) rs) :
    ServiceResident.Cleanup.TimedFor (Post ram p rs) mem f nonce e := by
  obtain ⟨u,n,s,t,fs,v,d,before,txt⟩ := sel
  intro q eq
  have hi := (d.before.pending.rows e.frame (.head _)).owner
  obtain ⟨c,a,z,_,k,_,next,o,cl,hand,ref,prot,_⟩ := (ServiceResident.paid_cut d hi eq).path
  refine ⟨u,n,s,t,fs,v,d,c,a,z,next,o,k,cl,hand,ref,prot,?_⟩
  have staged : Text (bytes c) := by
    apply txt.move
    intro p hp
    rcases hp with low | high
    · exact (hand.below p (by omega)).trans (Admission.frame u hi p (.inl (by omega)))
    · exact (hand.frame p (by omega) (.inr (by omega))).trans (Admission.frame u hi p (.inr (by omega)))
  intro b g irr raised i j l le
  obtain ⟨stop,fail,debit⟩ := prot.expire b g irr raised i j l le
  have stopped : Text (bytes stop) := by
    apply staged.move
    intro p hp
    exact (expiration fail p hp).trans (congrArg (fun w : Backend.X64.XSt => w.m.mem p) ref.fixed)
  obtain ⟨failed,restored⟩ := expiry ref fail
  have kept := (before.trans (handoff hi hand)).trans (failed.trans restored)
  refine ⟨stop,fail,debit,direct_link stopped,ServiceResidentBus.certify
    ⟨direct_link (stopped.move ?_),expired_ready fail _⟩,tr.move kept.bytes⟩
  intro p hp
  apply ServicePilotRestoreRaw.off
  unfold Site at hp
  unfold ServicePilotKeptMasked.Masked
  omega

#print axioms Selected.timed

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
