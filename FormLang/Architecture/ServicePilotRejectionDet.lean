import FormLang.Architecture.ServicePilotPollRejected

namespace FormLang.Architecture.ServicePilotPollRejected
open ServicePilotWireWindow (Bytes Block)
open ServicePilotWireStop (Cut Refused)
open ServicePilotWireCut (Stopped)
open ServicePilotWirePoll (Status)
open ServicePilotMailExamples (serial)

variable {s : Status} {bs unread unread' : Bytes} {c c' a a' : Cut}
  {log log' : List Block} {j j' : Nat}

private theorem sameCandidate (r : Reached s bs c log unread a j)
    (ref : Refused 6 serial bs c') (wire : Stopped 6 serial bs c' log' unread') :
    c = c' ∧ log = log' ∧ unread = unread' := by
  obtain rfl := ServicePilotStopConverse.unique r.candidate ref (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  exact ⟨rfl, r.wire.unique wire⟩

theorem Reached.unique (r : Reached s bs c log unread a j)
    (r' : Reached s bs c' log' unread' a' j') :
    c = c' ∧ log = log' ∧ unread = unread' ∧ a = a' ∧ j = j' := by
  obtain ⟨rfl,rfl,rfl⟩ := sameCandidate r r'.candidate r'.wire
  refine ⟨rfl,rfl,rfl,Option.some.inj (r.cut.symm.trans r'.cut),?_⟩
  cases ok : (front s log).success with
  | true => exact (r.complete ok).2.1.unique (r'.complete ok).2.1
  | false => exact (r.early ok).1.trans (r'.early ok).1.symm

theorem Reached.supplied (r : Reached s bs c log unread a j) : ¬ NeedsByte s bs := by
  rintro ⟨_,_,_,_,_,ref,wire,wait,sent,rx⟩
  obtain ⟨rfl,rfl,rfl⟩ := sameCandidate r ref wire
  have ok : (front s log).success := by rw [sent]
  obtain ⟨_,eq,last⟩ := (r.complete ok).2.1
  cases sent.symm.trans eq
  rw [ite_eq_left wait,rx] at last
  exact Bool.noConfusion (Prod.mk.inj last).2

theorem Reached.rejected (r : Reached s bs c log unread a j) :
    ServicePilotWireWindow.loop 6 serial bs = none := by
  have cut := ServicePilotStopConverse.recover r.candidate (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  exact (ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).1

#print axioms Reached.unique
#print axioms Reached.supplied
#print axioms Reached.rejected
end FormLang.Architecture.ServicePilotPollRejected
