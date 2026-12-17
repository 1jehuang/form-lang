import FormLang.Architecture.ServiceResidentRefusalSweep
import FormLang.Architecture.ServiceResidentRefusalDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem later {ram f h origin s x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x bs rs es z xs ops a k) (c : Issue.Kept origin x) :
    Packet.Each (fun u _ => Anchor origin u) es xs := by
  induction p with
  | stop => exact .nil
  | turn t _ ih =>
    have d := c.intake t.valid t.cursor t.before
    exact (sweep t.path.steps ⟨d.saved, d.text, rfl⟩).append (ih t.path.kept)

theorem ordered {ram f h origin x b bs es u z rs xs a k}
    (p : Issue.Completion ram f h origin x b bs es u z rs xs a k) (c : Anchor origin x) :
    Packet.Each (fun v _ => Anchor origin v) es xs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, first, tail⟩ := p.path
  exact (sweep first.steps c).append (later tail.steps first.kept)

#print axioms later
#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
