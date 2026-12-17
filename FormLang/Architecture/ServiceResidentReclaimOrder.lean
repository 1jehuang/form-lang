import FormLang.Architecture.ServiceResidentReclaimAfter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Reset bytes at the probe associated with an ordered entry. -/
def Present (x : XSt) (_ : Sys.KResident.Entry) := Object x.m.mem

theorem Object.sweep {ram f nonce last x cs es z xs ops a k} (obj : Object x.m.mem)
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) :
    Packet.Each Present es xs ∧ Object z.m.mem := by
  induction s with
  | idle _ miss => exact ⟨.nil, obj.scheduled miss.call.frame⟩
  | hit _ pick _ _ _ d _ ih =>
    have probe := obj.scheduled pick.frame
    obtain ⟨rest, final⟩ := ih (probe.after d)
    exact ⟨.cons probe rest, final⟩

private theorem Object.trace {ram f h origin s x bs rs es z xs ops a k} (obj : Object x.m.mem)
    (d : Issue.Trace ram f h origin s x bs rs es z xs ops a k) :
    Packet.Each Present es xs ∧ Object z.m.mem := by
  induction d with
  | stop => exact ⟨.nil, obj⟩
  | turn t _ ih =>
    have frame := ServiceResidentWipe.Scrub.received t.valid t.cursor t.before.pending
    obtain ⟨front, next⟩ := Object.sweep (obj.keep fun u lo => frame u (.inl lo)) t.path.steps
    obtain ⟨back, final⟩ := ih next
    exact ⟨front.append back, final⟩

/-- In the fixed resident projection, every ordered probe and the final state
retain the reset object across all turns. -/
theorem Object.completion {ram f h origin x b bs es u z rs xs a k} (obj : Object x.m.mem)
    (d : Issue.Completion ram f h origin x b bs es u z rs xs a k) :
    Packet.Each Present es xs ∧ Object z.m.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, front, back⟩ := d.path
  obtain ⟨first, next⟩ := obj.sweep front.steps
  obtain ⟨rest, final⟩ := next.trace back.steps
  exact ⟨first.append rest, final⟩

#print axioms Object.sweep
#print axioms Object.completion

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
