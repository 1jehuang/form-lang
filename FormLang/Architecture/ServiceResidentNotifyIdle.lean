import FormLang.Architecture.ServiceResidentNotifySource

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)

private theorem service_idle {ram w d decision response b j}
    (p : Issue.Service ram w d decision response b j) (m : w.m.mem 0x109000 = 0) :
    b.m.mem 0x109000 = 0 := by
  cases p with
  | reject | cancel => exact m
  | invoke _ _ reset => exact reset.erased.token

theorem published_idle {ram f nonce n s t fs} {x : XSt} {e y w b j}
    (m : x.m.mem 0x109000 = 0) (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    (Controller.publish b e.frame.owner).m.mem 0x109000 = 0 := by
  refine (a.output.frame 0x109000 (by omega)).trans ((a.clearSlot.keep.frame 0x109000 (by omega)).trans ?_)
  apply service_idle a.service
  exact (a.issue.mirror 0x109000 (by omega) (by omega)).trans
    ((Admission.frame x a.issue.parsed.row.owner 0x109000 (by omega)).trans m)

theorem idle {ram f nonce st d j ops x e a v bank fs t n z origin c gs y}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (m : x.m.mem 0x109000 = 0) (q : Advance.Passage origin x e c gs z y) :
    y.m.mem 0x109000 = 0 := by
  obtain ⟨_, _, _, _, _, b, _, _, settled, _, _, _, pub, _⟩ := p.sent.origin.path
  have ack := (p.safe p.ack.path.run).2.2.2.1 0x109000 (by unfold Echo.Scratch; omega)
  have tx : (Transmit.machine t).m.mem = v.m.mem := p.sent.path.frame.2.2.1
  rw [q.frame.keep 0x109000 (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide),
    ack, tx, pub.memory]
  exact published_idle m settled

#print axioms published_idle
#print axioms idle

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
