import FormLang.Architecture.ServiceResidentIssueOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Enroll (machine)

/-- In the fixed 64-bit resident projection, the actual terminal run supplies
the loaded state and word bounds for the same overlaid intake. -/
theorem booted {ram cpu plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x)
    (a : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    {ie irq q z rs} (actual : Relay.execute x ie st d irq q = some (z,rs))
    (done : Relay.Terminal z) :
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ServiceResidentBus.ticks q = Submit.elapsed h b p lo hi k ∧
      z = .active v ∧ Submit.Served ram x inputs h b bs t u n st j y v last cost ∧
      Words (machine y) ∧ ∃ init, Submit.Loaded ram x h b st d init k y v := by
  have en := (a.gate.relay.enabled ie irq).mp ⟨q,z,rs,actual,done⟩
  obtain ⟨s,k,y,v,cont,o,loaded,charge,go⟩ := Relay.paid boot a.gate.relay.toDelivery irq en
  obtain ⟨s',c,sel⟩ := a.gate.relay.search.selected irq en
  have same : s' = s := Option.some.inj (c.run.path.run.symm.trans cont.run.path.run)
  subst s'
  have text := (Submit.starting boot (sel ie).1.trace.actual).1
  have moved := o.move (Enroll.Fabric.traffic_ready boot q)
  obtain ⟨y',v',other⟩ := moved.load (text.overlay (s := s) (Nonce.Shared.traffic x q).1)
  obtain ⟨rfl,rfl⟩ := loaded.overlay other
  have time := ((go ie).1.first q).mp ⟨z,rs,actual,done⟩
  obtain ⟨path,last,cost,served⟩ := (go ie).2 q time
  have eq := congrArg Prod.fst (Option.some.inj (actual.symm.trans path))
  exact ⟨s,k,_,_,last,cost,cont,charge,time,eq,served,
    ready loaded a.gate.relay.search.header.start.valid (Nonce.Shared.traffic x q).1,
    _,other⟩

#print axioms booted

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
