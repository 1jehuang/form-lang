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

theorem prior_price (p : Notify.Cycle r u w m (.send s)) :
    ∃ late, late ≤ 9 ∧ late ≤ s.reads-a.first-64 ∧ m = 8*(s.reads-a.first)+720+3*late := by
  cases p with
  | drain _ prior fin =>
    cases fin with
    | sent out =>
      have size := out.record.2.2.2.2.mp rfl
      have lower := (Transmit.sent out.walk).2.2.1
      have last := out.reads
      simp only [Notify.bill, size, ↓reduceIte, show 4 ≤ (12 : Nat) by decide] at lower ⊢
      cases prior with
      | accepted ex _ _ =>
        cases ex with
        | accepted tx rx =>
          obtain ⟨_, full, _, tl, _, cost⟩ := tx.result
          have len := full.mp rfl
          simp only [↓reduceIte] at tl cost
          have te := tx.reads
          have re := rx.reads
          obtain ⟨_, rl, _, ⟨late, bound, slack, time⟩, _⟩ := rx.plan.time
          rw [Advance.ticks, cost.1]
          exact ⟨late, bound, by omega, by omega⟩

#print axioms prior_price
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
