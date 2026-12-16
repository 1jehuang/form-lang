import FormLang.Architecture.ServiceResidentSubmitSegment
import FormLang.Architecture.ServiceResidentSubmitRebase
import FormLang.Architecture.ServiceResidentSubmitTotal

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

/-- A checked first batch. Status and data stay on the original tapes. After
  the CALL, the scheduler uses its explicit warm translation and the rest of
  the body uses the projected controller relations, not new instruction runs. -/
structure Delivery (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace)
    (u : State) (n : Book) (p : S) (lo hi : Nat) : Prop where
  search : Done.Bus.Search ram x f st d j h (b::bs) t u n p lo hi
  advance : ∀ irq, Mask.Enough irq p.reads (lo-p.reads-1) → ∃ s k y v,
    Mask.Continued ram x f st d j h (b::bs) t u n p lo hi irq s ∧
    Opening ram x h b st d s k ∧ Loaded ram x h b st d s k y v ∧
    Walk st k (rest h b bs) j true (rest h b bs) ∧ Charge h b p lo hi k ∧
    ∀ ie, let len := Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (hi-lo)
          Done.Bus.Limit x ie st d irq len (.active s) ∧
          ∀ q, ticks q = len → Segment ram x ie st d irq q (price b hi k) s v ∧
          ∀ r, ticks r = price b hi k → let z := Nonce.Shared.traffic x (q++r)
            ticks (q++r) = elapsed h b p lo hi k ∧
            execute x ie st d irq q r = some (merge z v) ∧
            ∃ last cost, Served ram x f h b bs t u n st j (overlay z.1 y) (overlay z.1 v) last cost

theorem delivery {ram cpu plan x f st tail j h b bs u n p lo hi m xs} {t : Stream.Trace}
    (boot : Startup.Run ram cpu plan x)
    (a : Done.Bus.Search ram x f st (offered t.input tail) j h (b::bs) t u n p lo hi)
    (verified : Verified h m xs u n (b::bs) t)
    (w : Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs))) :
    Delivery ram x f st (offered t.input tail) j h b bs t u n p lo hi := by
  refine ⟨a,?_⟩
  intro irq en
  obtain ⟨s,c,sel⟩ := a.selected irq en
  obtain ⟨k,o,more⟩ := opening a verified en c
  have text := (starting boot (sel false).1.trace.actual).1
  obtain ⟨y,v,l⟩ := o.load text
  refine ⟨s,k,y,v,c,o,l,more,charge a c o l,?_⟩
  have path := l.path
  rw [c.cursor] at path
  intro ie
  refine ⟨(sel ie).1,?_⟩
  intro q time
  have seg := segment boot (sel ie).1 time o.pc path
  refine ⟨seg,?_⟩
  intro r exactTime
  exact ⟨by rw [ticks_append, time, exactTime]; rfl, (seg.finish r exactTime).1,
    o.complete text l verified f w (Enroll.Fabric.traffic_ready boot (q++r))⟩

#print axioms Delivery
#print axioms delivery

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
