import FormLang.Architecture.ServiceResidentRenewPool
import FormLang.Architecture.ServiceResidentRenewWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem magic {ram f nonce st d j ops x e a v bank fs t n z origin c y}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (m : Literal x.m.mem) (q : Advance.Passage origin x e c [] z y) : Literal y.m.mem := by
  obtain ⟨_, _, _, _, _, b, _, _, settled, _, _, _, pub, _⟩ := p.sent.origin.path
  apply Literal.scheduled _ q.frame
  apply (m.published settled).keep
  intro addr lo
  have ack := (p.safe p.ack.path.run).2.2.2.1 addr (by unfold Echo.Scratch; omega)
  have tx : (Transmit.machine t).m.mem = v.m.mem := p.sent.path.frame.2.2.1
  rw [ack, tx, pub.memory]

theorem handoff {ram f nonce st d j ops x e a v bank fs t n z origin c y u i r out k bytes s}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (m : Literal x.m.mem) (q : Advance.Passage origin x e c [] z y)
    (sent : Notify.Outcome origin y e.number u i r out k true bytes s) :
    Ready origin e.number s ∧ Controller.Live ram nonce e.number bank [] (machine s) ∧
    Scheduler.Table (machine s) (Sys.Kernel.rec e.frame.owner) 0 ∧ Controller.CleanStage (machine s) := by
  obtain ⟨_, _, _, ring, live, _⟩ := q.drained p
  have clean : Controller.CleanStage y := (q.clean p q.route.path).1.stage
  refine ⟨⟨sent.success rfl, ?_, ?_⟩, ?_⟩
  · rw [sent.base]; exact q.armed
  · rw [sent.base]; exact ⟨magic p m q, live.seq⟩
  · refine remains (s := Notify.entry y i r out) ?_ ?_ ?_ ?_ sent.sp
    · rw [Notify.entry_cpu]; exact live
    · rw [Notify.entry_cpu]; exact ring
    · rw [Notify.entry_cpu]; exact clean
    · rw [sent.base]; exact Mask.Keeps.self y

#print axioms magic
#print axioms handoff
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
