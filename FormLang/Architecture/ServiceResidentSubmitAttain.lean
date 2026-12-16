import FormLang.Architecture.ServiceResidentSubmitDelivery
import FormLang.Architecture.ServiceResidentSubmitFast
import FormLang.Architecture.ServiceResidentReusePulses

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)
open ServiceResident.Grant.Restart

/-- Only CPU pulses are adjusted. Both lists of device operations are
unchanged. No wake offer is required for an immediately ready mask. -/
theorem Delivery.attain {ram cpu plan x f d j h b bs t u n p lo hi}
    (a : Delivery ram x f (fun _ => 0x21) d j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x) (ie : Bool) (irq : Mask.Supply) (q r : List Pulse) :
    ∃ i k y v last cost, let q' := Reuse.place q i
                         let r' := Reuse.place r k
                         let z := Nonce.Shared.traffic x (q++r)
                         events q' = events q ∧ events r' = events r ∧
                         ticks (q'++r') = 2115 + 234*h.accounts.length + work b.packets ∧
                         execute x ie (fun _ => 0x21) d irq q' r' = some (v,z.2) ∧
                         Served ram x f h b bs t u n (fun _ => 0x21) j y v last cost := by
  have low := (fast boot a.search).2.1
  obtain ⟨s,l,y,v,c,o,_,_,_,go⟩ := a.advance irq (by simp [Mask.Enough, low])
  let i := Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (hi-lo)
  let k := price b hi l
  obtain ⟨time,eq,last,cost,result⟩ := ((go ie).2 _ (Reuse.fit q i).1).2 _ (Reuse.fit r k).1
  have same : Nonce.Shared.traffic x (Reuse.place q i ++ Reuse.place r k) =
      Nonce.Shared.traffic x (q++r) := by
    unfold Nonce.Shared.traffic
    rw [events_append,events_append,(Reuse.fit q i).2,(Reuse.fit r k).2]
  rw [same] at eq result
  exact ⟨i,k,_,_,last,cost,(Reuse.fit q i).2,(Reuse.fit r k).2,
    time.trans (fastest boot a.search o c.cursor),eq,result⟩

#print axioms Delivery.attain

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
