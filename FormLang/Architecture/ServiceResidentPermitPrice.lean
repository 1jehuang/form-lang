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
  rw [prior] at bill
  clear h reader p choice prior
  unfold Mask.acceptedCost Mask.lowCost Mask.pollCost at bill
  refine ⟨?_, ?_, ?_, ?_, late, if lo-s.reads-1 = 0 then 0 else 4,
    if q.reads-lo = 1 then 0 else 3, cap, by split <;> simp, by split <;> simp, ?_⟩
  all_goals split at bill <;> split at bill <;> (try simp only [*, ↓reduceIte]) <;> omega

#print axioms Accepted.price

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
