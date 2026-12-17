import FormLang.Architecture.ServiceResidentAdvanceReload
import FormLang.Architecture.ServiceResidentAdvanceFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Dispatch.Low (touch)

def idleEnd (y : XSt) := exec1 (.test 0) (reload y)

theorem idle_end {x y : XSt} {m c} (miss : Scheduler.Miss (touch x 0x11af98) y m c)
    (sp : x.r RSP = 0x11af90) (zero : x.r 14 = 0) (ports : Transmit.Ports x) :
    Scheduler.Frame x (idleEnd y) ∧ (idleEnd y).r 14 = 0 ∧ Transmit.Ports (idleEnd y) ∧
    (idleEnd y).r 13 = m ∧ (idleEnd y).r 0 = 0 ∧ Scheduler.Table (idleEnd y) (c.output.mem CUR) 0 := by
  have p := Transmit.missed (x := touch x 0x11af98) ports miss
  have f := miss.call.frame
  refine ⟨⟨f.sp, f.keep⟩, ?_, ⟨p.1, p.2⟩, miss.call.mask, miss.result,
    miss.after.transport (fun _ _ => rfl)⟩
  have h := (Scheduler.enteredWithFlag .idle (x := touch x 0x11af98) sp).2
  obtain ⟨_, _, native, _, rfl⟩ := miss.call.path
  exact (native.preserved 14 (by decide)).trans (h.trans zero)

#print axioms idle_end
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
