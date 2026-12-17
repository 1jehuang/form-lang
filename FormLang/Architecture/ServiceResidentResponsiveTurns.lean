import FormLang.Architecture.ServiceResidentResponsiveSelect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)

open ServiceResidentWipe

theorem turn_bound {ram x h f st d irq p rows k m dst cap} (w : Window st cap)
    (a : Turn ram x h f st d irq p rows k m dst) (defined : ∀ s n t, dst ≠ .parked s n t) :
    m ≤ readerLimit cap ∧ (∀ q, dst = .next q → m ≤ pickLimit cap) := by
  have widen := Nat.le_add_right (pickLimit cap) 96000085
  cases a with
  | broken _ | quiet _ _ => exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | parked _ _ => exact (defined _ _ _ rfl).elim
  | stop _ read _ =>
    refine ⟨?_, fun _ e => by cases e⟩
    cases read with
    | refused reason bound _ => exact refused w reason.1 bound
    | search c _ _ => exact Nat.le_trans (chosen w c) widen
    | stop c walk _ _ => exact stop_bill w c walk
  | declined input _ | served input _ _ =>
    cases input with
    | search _ c _ => exact ⟨Nat.le_trans (chosen w c) widen, fun _ _ => chosen w c⟩

/-- Continuing legs pay only for selection. Only the final leg can pay for DONE. -/
theorem session_bound {ram x h f st d irq p xs dst cap} (w : Window st cap)
    (a : Session ram x h f st d irq p xs dst) (defined : ∀ s n t, dst ≠ .parked s n t) :
    (xs.map Leg.mask).sum ≤ xs.length * pickLimit cap + 96000085 ∧
    (∀ q, dst = .next q → (xs.map Leg.mask).sum ≤ xs.length * pickLimit cap) := by
  induction a with
  | nil _ => simp
  | last _ turn _ => simpa [readerLimit] using turn_bound w turn defined
  | more _ turn _ ih =>
    have head := (turn_bound w turn (by intros; intro e; cases e)).2 _ rfl
    obtain ⟨total, next⟩ := ih defined
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    constructor
    · omega
    · intro q eq
      have tail := next q eq
      omega

#print axioms turn_bound
#print axioms session_bound

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
