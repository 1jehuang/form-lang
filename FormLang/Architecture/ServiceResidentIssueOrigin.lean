import FormLang.Architecture.ServiceResidentPacket
import FormLang.Architecture.ServiceResidentIssueReady

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Enroll (machine)

/-- In the fixed 64-bit resident projection, the actual terminal run supplies
word bounds on the same overlaid intake used by the served witness. -/
theorem start {ram cpu plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x)
    (a : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    {ie irq q z rs} (actual : Relay.execute x ie st d irq q = some (z,rs))
    (done : Relay.Terminal z) :
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ServiceResidentBus.ticks q = Submit.elapsed h b p lo hi k ∧
      z = .active v ∧ Submit.Served ram x inputs h b bs t u n st j y v last cost ∧
      Words (machine y) := by
  have en := (a.gate.relay.enabled ie irq).mp ⟨q,z,rs,actual,done⟩
  obtain ⟨s,k,y,v,cont,_,loaded,charge,go⟩ := Relay.paid boot a.gate.relay.toDelivery irq en
  have time := ((go ie).1.first q).mp ⟨z,rs,actual,done⟩
  obtain ⟨path,last,cost,served⟩ := (go ie).2 q time
  have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans path))
  exact ⟨s,k,_,_,last,cost,cont,charge,time,eq,served,
    ready loaded a.gate.relay.search.header.start.valid (Nonce.Shared.traffic x q).1⟩

#print axioms start

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
