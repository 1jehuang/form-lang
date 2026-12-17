import FormLang.Architecture.ServiceResidentTransmitIntake
import FormLang.Architecture.ServiceResidentIssueBoot
import FormLang.Architecture.ServiceResidentRelayContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem pushRegs (x : XSt) : (exec1 (.push 0) x).r = (x.set RSP (x.r RSP - 8)).r := by
  simp only [exec1, x86, XSt.r, X86.step]
  split <;> rfl

/-- Both live UART operands at the translated CALL in the fixed 64-bit projection. -/
theorem booted {ram cpu plan x st d h b ie irq q v rs y}
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,rs))
    (done : Relay.Terminal (.active v))
    (pick : Submit.Picked h b y v) : Ports (Enroll.machine y) := by
  rcases (Relay.observed boot actual done).result with
    ⟨⟨_,out⟩,_⟩ | ⟨_,_,_,_,_,_,eq,o,l⟩
  · cases out
  cases eq
  have live := submitted (opening o l) l.back
  obtain ⟨_,_,_,_,_,_,_,call,_⟩ := pick.first
  have entry : Ports (Scheduler.enter .probe (Enroll.machine y)) := by
    rw [← call]
    exact live
  simp only [Ports, Scheduler.enter, BootCallSite.call] at entry
  simp [pushRegs, RSP] at entry
  exact entry

#print axioms booted

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
