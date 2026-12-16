import FormLang.Architecture.ServiceResidentPacketKeep
import FormLang.Architecture.ServiceResidentGateHead
import FormLang.Architecture.ServiceResidentSubmitServed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

/-- Recover the controller image before the first projected probe call. -/
theorem restore {ram f h y v b bs es u z k} (p : Submit.Picked h b y v)
    (a : Submit.Completion ram f h (Enroll.machine y) b bs es u z k)
    (text : Code (Enroll.machine v).m.mem) : Code (Enroll.machine y).m.mem := by
  obtain ⟨_, _, _, _, eq, _, _, call, _⟩ := p.first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,pick⟩,_,d,_⟩ := Gate.head a eq
  have sp := pick.frame.sp.symm.trans d.before.sp
  have mem := congrArg (fun x : XSt => x.m.mem) call
  change (Enroll.machine v).m.mem = (Scheduler.enter .probe (Enroll.machine y)).m.mem at mem
  apply text.keep
  intro addr lo _
  rw [mem]
  exact ((Scheduler.entered .probe sp).keep addr (by unfold Scheduler.Private; omega)).symm

#print axioms restore
end FormLang.Architecture.ServiceResidentWitnessElf.Packet
