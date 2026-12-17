import FormLang.Architecture.ServiceResidentIssueBoot
import FormLang.Architecture.ServiceResidentIssueSequence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Enroll (machine)

/-- Recover the retained pre-call machine from the terminal relay in the fixed 64-bit projection. -/
theorem launch {ram cpu plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x)
    (a : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    {ie irq q z rs} (actual : Relay.execute x ie st d irq q = some (z,rs))
    (done : Relay.Terminal z) :
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ServiceResidentBus.ticks q = Submit.elapsed h b p lo hi k ∧
      z = .active v ∧ Submit.Served ram x inputs h b bs t u n st j y v last cost ∧
      Kept x (machine y) ∧ ∃ init, Submit.Loaded ram x h b st d init k y v := by
  obtain ⟨s,k,y,v,last,cost,cont,charge,time,eq,served,fits,init,loaded⟩ := booted boot a actual done
  subst z
  have code := Packet.restore served.picked served.body (Packet.attached boot actual)
  exact ⟨s,k,y,v,last,cost,cont,charge,time,rfl,served,
    ⟨code,fits,loaded.savedFrame,loaded.clean,loaded.text⟩,init,loaded⟩

#print axioms launch

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
