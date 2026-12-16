import FormLang.Architecture.ServiceResidentRelayAvailable

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
open Sys.KResident hiding State

/-- Only the reviewed stream supplies the service evidence. The observation
may end with arbitrary device work after the first scheduler CALL. -/
structure Delivery (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace)
    (u : Sys.KResident.State) (n : Review.Book) (p : S) (lo hi : Nat) : Prop extends
    Submit.Delivery ram x inputs st d j h b bs t u n p lo hi where
  enabled : ∀ ie irq, (∃ q z rs, execute x ie st d irq q = some (z,rs) ∧ Terminal z) ↔
    Mask.Enough irq p.reads (lo-p.reads-1)
  reached : ∀ {ie irq q z rs}, execute x ie st d irq q = some (z,rs) → Terminal z →
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ticks q = Submit.elapsed h b p lo hi k ∧ z = .active v ∧
      Submit.Served ram x inputs h b bs t u n st j y v last cost

theorem delivery {ram c plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram c plan x)
    (a : Submit.Delivery ram x inputs st d j h b bs t u n p lo hi) :
    Delivery ram x inputs st d j h b bs t u n p lo hi := by
  refine ⟨a,available boot a,?_⟩
  intro ie irq q z rs r done
  have en := (available boot a ie irq).mp ⟨_,_,_,r,done⟩
  obtain ⟨s,k,y,v,cont,_,_,charge,go⟩ := paid boot a irq en
  have time := ((go ie).1.first q).mp ⟨_,_,r,done⟩
  obtain ⟨path,last,cost,body⟩ := (go ie).2 q time
  exact ⟨s,k,_,_,last,cost,cont,charge,time,(Prod.mk.inj (Option.some.inj (r.symm.trans path))).1,body⟩

#print axioms Delivery
#print axioms delivery

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
