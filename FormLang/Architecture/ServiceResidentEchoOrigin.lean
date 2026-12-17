import FormLang.Architecture.ServiceResidentEchoOutcome
import FormLang.Architecture.ServiceResidentEchoBefore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem ticket (v : XSt) (out : List UInt8) :
    record (source v out) fields = Answer.ticket v := by
  rfl

theorem prepared {ram f nonce st j ops x e a v bank fs t}
    (s : Transmit.Sent ram f nonce st j ops x e a v bank fs t) :
    let z := Transmit.machine t
    Ready (source z t.sent) ∧ record (source z t.sent) fields = e.ack nonce ∧
    z.r 13 = x.r 13 ∧ z.r 5 = e.frame.owner ∧ Controller.Sanitized ram e fs z ∧
    Admission.Holds bank z := by
  obtain ⟨clean, accounts, ack, ports, owner, _⟩ := s.origin.preserves s.path
  obtain ⟨sp, mask, _, _, _, code, small⟩ := before s
  exact ⟨⟨attached code, sp, small, ports.2⟩, (ticket _ _).trans ack, mask, owner, clean, accounts⟩

#print axioms ticket
#print axioms prepared

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
