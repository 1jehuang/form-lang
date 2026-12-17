import FormLang.Architecture.ServiceResidentNotifyIdle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

/-- Inactive token at the probe associated with an ordered entry. -/
def Dormant (x : XSt) (_ : Entry) := x.m.mem 0x109000 = 0

private theorem scheduled_idle {x y} (frame : Scheduler.Frame x y) :
    y.m.mem 0x109000 = x.m.mem 0x109000 :=
  frame.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)

private theorem dormantSweep {ram f nonce last x cs es z xs ops a k} (m : x.m.mem 0x109000 = 0)
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) :
    Packet.Each Dormant es xs ∧ z.m.mem 0x109000 = 0 := by
  induction s with
  | idle _ miss => exact ⟨.nil, (scheduled_idle miss.call.frame).trans m⟩
  | hit _ pick _ _ _ d _ ih =>
    have probe := (scheduled_idle pick.frame).trans m
    obtain ⟨rest, final⟩ := ih ((scheduled_idle (Scheduler.advance_frame _)).trans (published_idle probe d))
    exact ⟨.cons probe rest, final⟩

private theorem dormantTrace {ram f h origin s x bs rs es z xs ops a k} (m : x.m.mem 0x109000 = 0)
    (d : Issue.Trace ram f h origin s x bs rs es z xs ops a k) :
    Packet.Each Dormant es xs ∧ z.m.mem 0x109000 = 0 := by
  induction d with
  | stop => exact ⟨.nil, m⟩
  | turn t _ ih =>
    have frame := (Intake.load t.valid t.cursor t.before.pending).2.2
    obtain ⟨front, next⟩ := dormantSweep ((scheduled_idle (Scheduler.activate_frame _ _)).trans
      ((frame _ (.inl (by decide))).trans m)) t.path.steps
    obtain ⟨back, final⟩ := ih next
    exact ⟨front.append back, final⟩

/-- In the fixed resident projection, every ordered probe and the final state
retain the inactive token across all turns. -/
theorem dormant {ram f h origin} {x : XSt} {b bs es u z rs xs a k} (m : x.m.mem 0x109000 = 0)
    (d : Issue.Completion ram f h origin x b bs es u z rs xs a k) :
    Packet.Each Dormant es xs ∧ z.m.mem 0x109000 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, front, back⟩ := d.path
  obtain ⟨first, next⟩ := dormantSweep m front.steps
  obtain ⟨rest, final⟩ := dormantTrace next back.steps
  exact ⟨first.append rest, final⟩

#print axioms dormant

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
