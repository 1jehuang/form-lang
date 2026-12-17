import FormLang.Architecture.ServiceResidentRefusalExchange

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem receipt {ram f nonce st d j ops x e a v bank fs t n z}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) (origin : XSt) :
    Exchange origin v st d a.first (Echo.cursor a) a.out (a.cost+n) (.ack z) := by
  have tx := p.sent.attempt
  obtain ⟨_, _, _, _, _, price⟩ := tx.result
  simp only [↓reduceIte] at price
  have ack := p.ack
  rw [← p.sent.reads] at ack
  have h := Exchange.accepted (origin := origin) tx ack
  rw [price.1] at h
  exact h

#print axioms receipt

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
