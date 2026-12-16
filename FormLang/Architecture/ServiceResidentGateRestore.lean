import FormLang.Architecture.ServiceResidentGateAttach
import FormLang.Architecture.ServiceResidentSubmitServed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

/-- Recover the guard before argument setup from the actual projected CALL. -/
theorem restore {h b y v} (p : Submit.Picked h b y v)
    (sp : (Enroll.machine y).r RSP = 0x11af90)
    (text : Text (Enroll.machine v).m.mem) : Text (Enroll.machine y).m.mem := by
  obtain ⟨_, _, _, _, _, _, _, call, _⟩ := p.first
  have mem := congrArg (fun x : XSt => x.m.mem) call
  change (Enroll.machine v).m.mem = (Scheduler.enter .probe (Enroll.machine y)).m.mem at mem
  refine ⟨Eq.trans ?_ text.body⟩
  rw [mem]
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [(Scheduler.entered .probe sp).keep _ (by unfold Scheduler.Private; omega)]

#print axioms restore
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
