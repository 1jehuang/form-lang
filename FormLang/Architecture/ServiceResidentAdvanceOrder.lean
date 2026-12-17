import FormLang.Architecture.ServiceResidentAdvanceSweep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)

private theorem orderedTrace {ram f h origin st x bs rs es z xs ops a k}
    (tr : Issue.Trace ram f h origin st x bs rs es z xs ops a k) :
    Agenda es xs (upcoming rs) := by
  induction tr with
  | stop => exact .nil
  | turn t _ ih =>
    exact Agenda.append (sweep t.path.steps ⟨_, t.cursor, rfl⟩ t.valid.maskFits
      t.drain.1 t.drain.2) ih

theorem ordered {ram f h origin x b bs es u z rs xs a k}
    (s : Issue.Completion ram f h origin x b bs es u z rs xs a k)
    (eq : x.r 13 = b.mask) : Agenda es xs (upcoming rs) := by
  have rounds := s.rounds
  obtain ⟨r, more, y, us, vs, front, back, j, l, tail, rfl, rfl, rfl, _, _, first, rest⟩ := s.path
  cases rounds with
  | cons valid frag no _ =>
    rw [← eq] at valid frag
    exact Agenda.append (sweep first.steps ⟨15, by decide, rfl⟩ valid.2 frag no)
      (orderedTrace rest.steps)

#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
