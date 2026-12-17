import FormLang.Architecture.ServiceResidentRenewRange
import FormLang.Architecture.ServiceResidentRenewBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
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
variable {m lo hi : Nat}

private theorem bounds {first i lo hi j late cost : Nat}
    (polls : first+64 ≤ i) (l : i < lo) (h : lo < hi) (tx : hi+12 ≤ j)
    (cap : late ≤ 9) (slack : late ≤ i-first-64)
    (bill : cost = 8*(j-first)+21349+3*late +
        (if lo=i+1 then 0 else 4)+(if hi=lo+1 then 0 else 3)) :
    first+78 ≤ j ∧ 21973 ≤ cost ∧
    cost ≤ 8*(j-first)+21383 ∧
    (cost = 21973 ↔ j = first+78) := by
  split at bill <;> split at bill <;> omega

private theorem success_bill {st : Status} {hi j : Nat} :
    Done.bill st hi j true 12 = 8*(j-hi)+85 := by
  simp only [Done.bill, show 4 ≤ 12 by decide, ↓reduceIte]

/-- Exact bill from the final publication. The delay terms count
non-immediate ACK reads and the two distinct STOP byte frontiers. -/
theorem Scheduled.price (p : Scheduled r m s lo hi) :
    (∃ late, late ≤ 9 ∧ duration st m s.reads lo hi j = 8*(j-a.first)+21349+3*late +
        (if lo=s.reads+1 then 0 else 4)+(if hi=lo+1 then 0 else 3)) ∧
    a.first+78 ≤ j ∧ 21973 ≤ duration st m s.reads lo hi j ∧
    duration st m s.reads lo hi j ≤ 8*(j-a.first)+21383 ∧
    (duration st m s.reads lo hi j = 21973 ↔ j = a.first+78) := by
  obtain ⟨late,cap,slack,prior⟩ := prior_price p.prior
  obtain ⟨l,h,_,tx,_,mask⟩ := p.range
  have polls := p.reader.polls.1
  have formula : duration st m s.reads lo hi j = 8*(j-a.first)+21349+3*late +
        (if lo=s.reads+1 then 0 else 4)+(if hi=lo+1 then 0 else 3) := by
    unfold duration
    rw [prior,success_bill,mask]
    omega
  exact ⟨⟨late,cap,formula⟩,bounds polls l h tx cap slack formula⟩

#print axioms Scheduled.price

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
