import FormLang.Architecture.ServiceResidentNotifyKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

/-- NEXT bytes at the probe associated with an ordered entry. -/
def Present (x : XSt) (_ : Entry) := Marker x.m.mem

theorem Marker.sweep {ram f nonce last x cs es z xs ops a k} (obj : Marker x.m.mem)
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) :
    Packet.Each Present es xs ∧ Marker z.m.mem := by
  induction s with
  | idle _ miss => exact ⟨.nil, obj.scheduled miss.call.frame⟩
  | hit _ pick _ _ _ d _ ih =>
    have probe := obj.scheduled pick.frame
    obtain ⟨rest, final⟩ := ih (probe.after d)
    exact ⟨.cons probe rest, final⟩

private theorem Marker.trace {ram f h origin s x bs rs es z xs ops a k} (obj : Marker x.m.mem)
    (d : Issue.Trace ram f h origin s x bs rs es z xs ops a k) :
    Packet.Each Present es xs ∧ Marker z.m.mem := by
  induction d with
  | stop => exact ⟨.nil, obj⟩
  | turn t _ ih =>
    have frame := ServiceResidentWipe.Scrub.received t.valid t.cursor t.before.pending
    obtain ⟨front, next⟩ := Marker.sweep (obj.keep (frame 0x1007d0 (.inl (by decide)))) t.path.steps
    obtain ⟨back, final⟩ := ih next
    exact ⟨front.append back, final⟩

/-- In the fixed resident projection, every ordered probe and the final state
retain the NEXT marker across all turns. -/
theorem Marker.completion {ram f h origin x b bs es u z rs xs a k} (obj : Marker x.m.mem)
    (d : Issue.Completion ram f h origin x b bs es u z rs xs a k) :
    Packet.Each Present es xs ∧ Marker z.m.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, front, back⟩ := d.path
  obtain ⟨first, next⟩ := obj.sweep front.steps
  obtain ⟨rest, final⟩ := next.trace back.steps
  exact ⟨first.append rest, final⟩

#print axioms Marker.sweep
#print axioms Marker.completion

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
