import FormLang.Architecture.ServiceResidentRenewScheduled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {m lo hi : Nat}

theorem Scheduled.range (p : Scheduled r m s lo hi) :
    s.reads < lo ∧ lo < hi ∧ hi-lo ≤ 1000000 ∧ hi+12 ≤ j ∧ j ≤ hi+12000000 ∧
    Mask.acceptedCost (lo-s.reads) (hi-lo) = 8*(hi-s.reads)+20+
      (if lo=s.reads+1 then 0 else 4)+(if hi=lo+1 then 0 else 3) := by
  obtain ⟨_, low, _⟩ := Mask.low_ok p.seen.low
  obtain ⟨_, limit, high, _⟩ := Nonce.success p.seen.high
  obtain ⟨_, _, start, stop⟩ := Transmit.sent p.send
  simp [Traffic.send, Sys.KResident.Stream.done_length] at start stop
  refine ⟨by omega, by omega, by omega, start, stop, ?_⟩
  unfold Mask.acceptedCost Mask.lowCost Mask.pollCost
  simp only [show (lo-s.reads-1 = 0) = (lo = s.reads+1) by apply propext; omega,
      show (hi-lo = 1) = (hi = lo+1) by apply propext; omega]
  split <;> split <;> omega

#print axioms Scheduled.range

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
