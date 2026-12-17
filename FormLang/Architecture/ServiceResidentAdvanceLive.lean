import FormLang.Architecture.ServiceResidentRefusal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}

/-- Recover the controller at the actual ACK cut of the resident projection. -/
theorem live (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    Controller.Live ram nonce e.number bank fs (Echo.machine z) := by
  obtain ⟨clean, held, seq, boot, _⟩ := p.final
  have sp : (Echo.machine z).r RSP = 0x11af90 := p.endpoint.2.2.1
  refine ⟨sp, ?_, held, clean.pending, seq, boot, clean.fresh⟩
  obtain ⟨_, _, _, _, _, b, _, _, settled, _, _, _, pub, _⟩ := p.sent.origin.path
  obtain ⟨_, _, delivery⟩ := settled.projected
  apply settled.post.reenter.transport (sp.trans (settled.caller.1.trans delivery.before.sp).symm)
  intro q hq
  have ack := (p.safe p.ack.path.run).2.2.2.1 q (by unfold Echo.Scratch; omega)
  have tx : (Transmit.machine t).m.mem = v.m.mem := p.sent.path.frame.2.2.1
  rw [ack, tx, pub.memory, Controller.publish, Publish.frame _ _ (by omega)]
  exact settled.clearSlot.keep.frame q (by omega)

theorem mapped (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (site : Scheduler.Site) : Scheduler.Mapped (Scheduler.spill site (Echo.machine z)) := by
  have l := live p
  apply Scheduler.mapped
  cases site with
  | probe => exact l.ready.source
  | idle =>
    apply ServicePilotFrameMachine.Source.transport l.ready.source
    · intro a h
      have := ServicePilotTableRun.cell_range h
      exact ite_eq_right (show a ≠ 0x11af98 by omega)
    · simp only [Scheduler.spill,XSt.setM,X86.upd,
        ite_eq_right (by decide : BootPair.token false + 8 ≠ 0x11af98)]

#print axioms live
#print axioms mapped

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
