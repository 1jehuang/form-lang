import FormLang.Architecture.ServiceResidentRepeatClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)

private theorem failed_ne_issue {origin ie u w irq n p io t} :
    drive origin ie u w irq n (.failed p) ≠ some (.issue io t) := by
  induction n generalizing p with
  | zero => simp [drive]
  | succ n ih =>
    rw [drive, tick]
    cases Refusal.step origin ie u w irq p with
    | none => intro h; cases h
    | some q => exact ih (p := q)

theorem issue_prefix {origin ie u w irq n io s t}
    (h : drive origin ie u w irq n (.issue io s) = some (.issue io t))
    (k : Nat) (le : k ≤ n) :
    ∃ v, drive origin ie u w irq k (.issue io s) = some (.issue io v) ∧
      Issue.drive k s = some v := by
  induction n generalizing s k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨s, rfl, rfl⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨s, rfl, rfl⟩
    | succ k =>
      rw [drive, tick] at h
      cases a : Issue.advance s with
      | none => rw [a] at h; cases h
      | some q =>
        rw [a] at h
        change drive origin ie u w irq n (branch io q) = _ at h
        unfold branch at h
        split at h
        · exact False.elim (failed_ne_issue h)
        · rename_i ok
          obtain ⟨v, hv, cut⟩ := ih h k (Nat.le_of_succ_le_succ le)
          refine ⟨v, ?_, ?_⟩
          · rw [drive, tick, a]
            change drive origin ie u w irq k (branch io q) = _
            rwa [branch, ite_eq_right ok]
          · rw [Issue.drive, a]; exact cut

#print axioms issue_prefix

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
