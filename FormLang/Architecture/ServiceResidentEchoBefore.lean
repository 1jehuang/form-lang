import FormLang.Architecture.ServiceResidentTransmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Live operands at the TX handoff in the fixed 64-bit resident projection. -/
theorem before {ram f nonce st j ops x e a v bank fs t}
    (s : Transmit.Sent ram f nonce st j ops x e a v bank fs t) :
    let z := Transmit.machine t
    z.r RSP = 0x11af90 ∧ z.r 13 = x.r 13 ∧ z.r 14 = x.r 14 ∧
    z.m.mem 0x11b400 = e.number ∧ z.m.mem 0x11b408 = nonce ∧ Code z.m.mem ∧ z.r 5 < 16 := by
  obtain ⟨_,_,_,_,_,b,_,_,d,_,_,_,pub,_⟩ := s.origin.path
  obtain ⟨_,_,delivery⟩ := d.projected
  obtain ⟨_,_,mem,tx⟩ := s.path.frame
  rw [Transmit.initial_machine] at mem tx
  have regs := pub.path.regs
  rw [Answer.entry_cpu] at regs
  dsimp only
  rw [mem, tx 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, s.origin.number, s.origin.session, s.origin.code, s.origin.small⟩
  · refine Eq.trans (tx RSP ?_ ?_ ?_ ?_ ?_ ?_) ((regs RSP ?_ ?_ ?_ ?_).trans
      (d.caller.1.trans delivery.before.sp)) <;> decide
  · refine Eq.trans (tx 13 ?_ ?_ ?_ ?_ ?_ ?_) ((regs 13 ?_ ?_ ?_ ?_).trans d.caller.2.1) <;> decide
  · refine Eq.trans (tx 14 ?_ ?_ ?_ ?_ ?_ ?_) ((regs 14 ?_ ?_ ?_ ?_).trans d.caller.2.2.2) <;> decide

#print axioms before

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
