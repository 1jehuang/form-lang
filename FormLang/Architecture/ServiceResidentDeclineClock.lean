import FormLang.Architecture.ServiceResidentDeclineDispatch
import FormLang.Architecture.ServiceResidentSubmitRate
import FormLang.Architecture.ServiceResidentDoneLimits
import FormLang.Architecture.ServiceResidentEnrollLatency

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentBus

/-- CALL through the first nonempty mask in the fixed 64-bit projection. -/
theorem Dispatch.cost {ram x ie st d f q s h} (a : Dispatch ram x ie st d f q s h) :
    ∃ p lo, Enroll.Started ram x st d h p ∧ Done.Choice st d f p lo s ∧
      ticks q = Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (s.reads-lo) := by
  obtain ⟨p,k,start,_,dec,time⟩ := a.source
  have pc := a.pc
  cases dec with
  | refused _ _ r => simp [r.pc] at pc
  | search c _ _ _ => exact ⟨p,_,start,c,time⟩
  | stop _ _ r _ => simp [r.pc] at pc

/-- Projected instruction bounds, charging actual status reads including idle polls. -/
theorem Dispatch.time {ram x ie st d f q s h} (a : Dispatch ram x ie st d f q s h) :
    1996 + 234*h.accounts.length ≤ ticks q ∧ ticks q ≤ 8*s.reads + 3528 := by
  obtain ⟨p,k,start,_,dec,time⟩ := a.source
  obtain ⟨len,cap,_⟩ := ServiceResident.Abort.header_shape start.valid
  obtain ⟨_,latency,_⟩ := start.latency
  have lower := dec.bound.2.2 a.pc
  have upper := dec.bound.1
  have pc := a.pc
  have mono : p.reads ≤ s.reads := by
    cases dec with
    | refused _ _ r => simp [r.pc] at pc
    | search c _ _ _ => exact Nat.le_of_lt (Nat.lt_trans c.low c.high)
    | stop _ _ r _ => simp [r.pc] at pc
  unfold Enroll.price at latency time
  omega

#print axioms Dispatch.cost
#print axioms Dispatch.time

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
