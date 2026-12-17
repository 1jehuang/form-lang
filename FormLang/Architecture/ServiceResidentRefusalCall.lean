import FormLang.Architecture.ServiceResidentRefusalDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem common {ram origin f h b bs t u n st j y v z k}
    (a : Submit.Served ram origin f h b bs t u n st j y v z k) :
    (Enroll.machine v).r 14 = (Enroll.machine y).r 14 ∧
      ∀ p, ¬ Scheduler.Private p → (Enroll.machine v).m.mem p = (Enroll.machine y).m.mem p := by
  obtain ⟨_, _, _, _, eq, _, _, call, _⟩ := a.picked.first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,pick⟩,_,d,_⟩ := Gate.head a.body eq
  have sp := pick.frame.sp.symm.trans d.before.sp
  obtain ⟨entered, flag⟩ := Scheduler.enteredWithFlag .probe sp
  refine ⟨(congrArg (fun x : XSt => x.r 14) call).trans flag, ?_⟩
  intro p hp
  exact (congrArg (fun x : XSt => x.m.mem p) call).trans (entered.keep p hp)

theorem Anchor.same_call {ram origin f h b bs t u n st j y v z k y' z' k'}
    (a : Submit.Served ram origin f h b bs t u n st j y v z k)
    (b' : Submit.Served ram origin f h b bs t u n st j y' v z' k')
    (h0 : Anchor origin (Enroll.machine y)) : Anchor origin (Enroll.machine y') := by
  obtain ⟨r, m⟩ := common a
  obtain ⟨r', m'⟩ := common b'
  have same := fun p hp => (m' p hp).symm.trans (m p hp)
  refine ⟨h0.saved.transport ?_, ServiceResidentWipe.Scrub.Text.move h0.text ?_,
    r'.symm.trans (r.trans h0.zero)⟩
  · intro p lo hi
    exact same p (by unfold Scheduler.Private; omega)
  · intro p site
    exact same p (by unfold ServiceResidentWipe.Scrub.Site at site; unfold Scheduler.Private; omega)

#print axioms common
#print axioms Anchor.same_call
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
