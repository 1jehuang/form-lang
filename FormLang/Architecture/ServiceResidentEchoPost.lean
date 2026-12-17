import FormLang.Architecture.ServiceResidentEchoIndex
import FormLang.Architecture.ServiceResidentEchoEndpoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {ram f nonce st d j ops x e a v bank fs t n z}

/-- ACK completion in the fixed 64-bit resident projection. -/
theorem Receipt.final (p : Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    Controller.Sanitized ram e fs (machine z) ∧ Admission.Holds bank (machine z) ∧
    (machine z).m.mem 0x11b400 = e.number ∧ (machine z).m.mem 0x11b408 = nonce ∧
    Answer.ticket (machine z) = e.ack nonce ∧ Packet.Code (machine z).m.mem ∧
    Transmit.Ports (machine z) ∧ z.sent = Traffic.stream true (a.ops nonce e) := by
  obtain ⟨clean, holds, _, mem, _⟩ := p.safe p.ack.path.run
  obtain ⟨_, _, _, num, session, code, _⟩ := before p.sent
  obtain ⟨_, ack, _, owner, _⟩ := prepared p.sent
  obtain ⟨_, _, _, bp, port, _⟩ := p.endpoint
  have hn := mem 0x11b400 (by unfold Scratch; decide)
  have hs := mem 0x11b408 (by unfold Scratch; decide)
  refine ⟨clean, holds, hn.trans num, hs.trans session, ?_, ?_, ⟨?_, port⟩,
    p.ack.path.frame.1.trans p.sent.output⟩
  · rw [ticket] at ack
    change Publish.ack (machine z) z.bp = _
    rw [Publish.ack, hn, hs, bp, ← owner]
    exact ack
  · apply code.keep
    intro q lo _
    exact mem q (by unfold Scratch; omega)
  · change z.base.r 3 = _
    rw [p.ack.path.frame.2.1]
    exact (p.sent.origin.preserves p.sent.path).2.2.2.1.1

#print axioms Receipt.final
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
