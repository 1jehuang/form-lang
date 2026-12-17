import FormLang.Architecture.ServiceResidentIssueActual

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
open Sys.KResident.Review (Book)
open ServicePilotWirePoll (Status)
open ServiceResident.Grant (Verified)

/-- The charged first dispatch and the actual first CALL use the same pulse
schedule. The CPU after the final miss comes from the new live path, not
from the previous controller projection. Only the guest invoice is equal. -/
structure Dispatch (ram : Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace)
    (u : State) (n : Book) (p : Enroll.S) (lo hi : Nat) : Prop where
  packets : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi
  issued : ∀ {ie irq q z replies}, Relay.execute x ie st d irq q = some (z,replies) → Relay.Terminal z →
    ∃ s l y v ref last rs xs a k,
      Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi l ∧ ServiceResidentBus.ticks q = Submit.elapsed h b p lo hi l ∧
      z = .active v ∧ Submit.Served ram x inputs h b bs t u n st j y v ref k ∧
      Result ram x inputs h b bs t u n st j y v last rs xs a k

theorem dispatch {ram cpu plan x inputs st d j h b bs t u n p lo hi m offers}
    (boot : Startup.Run ram cpu plan x)
    (packets : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (verified : Verified h m offers u n (b::bs) t)
    (walk : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs))) :
    Dispatch ram x inputs st d j h b bs t u n p lo hi := by
  refine ⟨packets,?_⟩
  intro ie irq q z replies actual stop
  obtain ⟨s,l,y,v,ref,c,cont,price,time,eq,old,keep,init,loaded⟩ := launch boot packets actual stop
  obtain ⟨last,rs,xs,a,k,r⟩ := report verified walk loaded keep inputs
  obtain ⟨hits,outer,ready⟩ := r.path.evidence keep
  have same := old.slices.1.trans r.service.1.symm
  exact ⟨s,l,y,v,ref,last,rs,xs,a,k,cont,price,time,eq,same ▸ old,r,first_live old.picked r.path,
    hits,outer,ready⟩

#print axioms Dispatch
#print axioms dispatch

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
