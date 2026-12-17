import FormLang.Architecture.ServiceResidentPermitDefs
import FormLang.Architecture.ServiceResidentRenewBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

/-- Separate the two retry setup charges from the eight-step poll cost.
This avoids splitting the joined response/ACK clock on each retry test. -/
private theorem priceMask {i j t : Nat} (l : i < j) (g : j < t) :
    ∃ low high, (low = 0 ∨ low = 4) ∧ (high = 0 ∨ high = 3) ∧
      Mask.acceptedCost (j-i) (t-j) = 8*(t-i)+20+low+high ∧
      (t = i+2 → low+high = 0) := by
  unfold Mask.acceptedCost Mask.lowCost Mask.pollCost
  split <;> split
  · exact ⟨0,0,.inl rfl,.inl rfl,by omega,fun _ => rfl⟩
  · exact ⟨0,3,.inl rfl,.inr rfl,by omega,by omega⟩
  · exact ⟨4,0,.inr rfl,.inl rfl,by omega,by omega⟩
  · exact ⟨4,3,.inr rfl,.inr rfl,by omega,by omega⟩

private theorem rate {i j lo t k late low high : Nat}
    (polls : i+64 ≤ j) (l : j < lo) (g : lo < t)
    (cap : late ≤ 9) (slack : late ≤ j-i-64) (limit : low+high ≤ 7)
    (quick : t = j+2 → low+high = 0)
    (bill : k = 8*(j-i)+720+3*late + (8*(t-j)+20+low+high)) :
    i+66 ≤ t ∧ 1268 ≤ k ∧ k ≤ 8*(t-i)+774 ∧ (k=1268 ↔ t=i+66) ∧
    k = 8*(t-i)+740+3*late+low+high := by
  refine ⟨by omega,by omega,by omega,⟨by omega,?_⟩,by omega⟩
  intro short
  have := quick (by omega)
  omega

theorem Accepted.price (h : Accepted r enabled u w irq k q) :
    a.first+66 ≤ q.reads ∧ 1268 ≤ k ∧ k ≤ 8*(q.reads-a.first)+774 ∧
    (k=1268 ↔ q.reads=a.first+66) ∧ ∃ late low high, late ≤ 9 ∧
    (low = 0 ∨ low = 4) ∧ (high = 0 ∨ high = 3) ∧
    k = 8*(q.reads-a.first)+740+3*late+low+high := by
  obtain ⟨m,s,lo,p,reader,_,_,choice,bill⟩ := h.arrival
  obtain ⟨late,cap,slack,prior⟩ := Renew.prior_price p
  have start := reader.polls.1
  have l := choice.low
  have g := choice.high
  obtain ⟨low,high,ll,hh,mask,quick⟩ := priceMask l g
  rw [prior,mask] at bill
  obtain ⟨minReads,minTime,maxTime,sharp,time⟩ :=
    rate start l g cap slack (low := low) (high := high) (by omega) quick bill
  exact ⟨minReads,minTime,maxTime,sharp,late,low,high,cap,ll,hh,time⟩

#print axioms Accepted.price

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
