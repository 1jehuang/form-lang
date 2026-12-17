import FormLang.Architecture.ServiceResidentNotifyKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

/-- NEXT survives the actual reply, receipt and selector in the fixed 64-bit projection. -/
theorem marker {ram f nonce st d j ops x e a v bank fs t n z origin c gs y}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (m : Marker x.m.mem) (q : Advance.Passage origin x e c gs z y) : Marker y.m.mem := by
  obtain ⟨_, _, _, _, _, b, _, _, settled, _, _, _, pub, _⟩ := p.sent.origin.path
  apply Marker.scheduled _ q.frame
  apply (m.published settled).keep
  have ack := (p.safe p.ack.path.run).2.2.2.1 0x1007d0 (by unfold Echo.Scratch; omega)
  have tx : (Transmit.machine t).m.mem = v.m.mem := p.sent.path.frame.2.2.1
  rw [ack, tx, pub.memory]

#print axioms marker

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
