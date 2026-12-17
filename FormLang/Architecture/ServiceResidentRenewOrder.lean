import FormLang.Architecture.ServiceResidentRenewPool

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem Literal.sweep {ram f nonce last x cs es z xs ops a k} (obj : Literal x.m.mem)
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) :
    Packet.Each Present es xs ∧ Literal z.m.mem := by
  induction s with
  | idle _ miss => exact ⟨.nil, obj.scheduled miss.call.frame⟩
  | hit _ pick _ _ _ d _ ih =>
    have probe := obj.scheduled pick.frame
    obtain ⟨rest, final⟩ := ih (probe.after d)
    exact ⟨.cons probe rest, final⟩

private theorem Literal.trace {ram f h origin s x bs rs es z xs ops a k} (obj : Literal x.m.mem)
    (d : Issue.Trace ram f h origin s x bs rs es z xs ops a k) :
    Packet.Each Present es xs ∧ Literal z.m.mem := by
  induction d with
  | stop => exact ⟨.nil, obj⟩
  | turn t _ ih =>
    have frame := ServiceResidentWipe.Scrub.received t.valid t.cursor t.before.pending
    obtain ⟨front, next⟩ := Literal.sweep (obj.keep (fun p lo => frame p (.inl lo))) t.path.steps
    obtain ⟨back, final⟩ := ih next
    exact ⟨front.append back, final⟩

/-- In the fixed resident projection, every ordered probe and the final state
retain the DONE bytes across all turns. -/
theorem Literal.completion {ram f h origin x b bs es u z rs xs a k} (obj : Literal x.m.mem)
    (d : Issue.Completion ram f h origin x b bs es u z rs xs a k) :
    Packet.Each Present es xs ∧ Literal z.m.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, front, back⟩ := d.path
  obtain ⟨first, next⟩ := obj.sweep front.steps
  obtain ⟨rest, final⟩ := next.trace back.steps
  exact ⟨first.append rest, final⟩

#print axioms Literal.sweep
#print axioms Literal.completion

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
