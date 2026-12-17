import FormLang.Architecture.ServiceResidentRenewCycle
import FormLang.Architecture.ServiceResidentRenewBounds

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

/-- Fixed 64-bit projection, charging actual excess reads without a wait cap. -/
theorem Cycle.time (p : Cycle r u w irq k b) : 1268 ≤ k ∧ ∃ view, Notify.snapshot b = some view ∧
    k ≤ 512021383 + 8*(view.reads-(a.first+64)) := by
  cases p with
  | wire prior =>
    have low := prior.bounds.2.2.2.1 _ _ rfl
    have high := prior.bounds.2.1
    exact ⟨by omega, _, rfl, by omega⟩
  | @later m s h q prior rd dec =>
    obtain ⟨_,low,high⟩ := prior.bounds.2.2.1 _ rfl
    have polls := rd.polls.1
    have bill := dec.billed
    have upper : m + (h + Done.extra q) ≤ 512021383 + 8*(q.reads-(a.first+64)) := by omega
    constructor
    · rcases dec.clock.done with pc | pc
      · have cleanup : 36 ≤ Done.extra q := by
          rw [Done.extra, ite_eq_left pc]
          cases decide (q.ax = 1) <;> decide
        omega
      · have floor := dec.bound.2.2 pc
        omega
    · unfold Done.finalState
      split <;> exact ⟨_, rfl, upper⟩

#print axioms Cycle.time
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
