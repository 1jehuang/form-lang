import FormLang.Architecture.ServiceResidentTransmitCarry
import FormLang.Architecture.ServiceResidentTransmitNext
import FormLang.Architecture.ServiceResidentTransmitSchedule

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

def Has (x : XSt) (_ : Entry) := Ports x

theorem sweep {ram f nonce last x cs es z xs ops a k}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) (p : Ports x) :
    Packet.Each Has es xs ∧ Ports z := by
  induction s with
  | idle _ miss => exact ⟨.nil, missed p miss⟩
  | hit _ pick _ _ _ paid _ ih =>
    have q := picked p pick
    obtain ⟨rest, final⟩ := ih (complete (settled q paid) _)
    exact ⟨.cons q rest, final⟩

private theorem later {ram f h origin state x bs rs es z xs ops a k}
    (s : Issue.Trace ram f h origin state x bs rs es z xs ops a k) (p : Ports x) :
    Packet.Each Has es xs ∧ Ports z := by
  induction s with
  | stop => exact ⟨.nil, p⟩
  | turn t _ ih =>
    obtain ⟨front, q⟩ := sweep t.path.steps (intake p _)
    obtain ⟨rest, final⟩ := ih q
    exact ⟨front.append rest, final⟩

theorem ordered {ram f h origin x b bs es u z rs xs a k}
    (s : Issue.Completion ram f h origin x b bs es u z rs xs a k) (p : Ports x) :
    Packet.Each Has es xs ∧ Ports z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, first, tail⟩ := s.path
  obtain ⟨front, q⟩ := sweep first.steps p
  obtain ⟨rest, final⟩ := later tail.steps q
  exact ⟨front.append rest, final⟩

#print axioms sweep
#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
