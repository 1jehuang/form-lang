import FormLang.Architecture.ServiceResidentDoneDrive
import FormLang.Architecture.ServiceResidentDoneCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

def endPC (pc : Nat) := pc = 0x1003da ∨ pc = 0x11e4c0

theorem Flow.cut {st d f n s t} (p : Flow st d f n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Flow st d f k s v ∧ Flow st d f (n-k) v t := by
  induction p generalizing k with
  | cpu h =>
    obtain ⟨v, a, b⟩ := h.cut k le
    exact ⟨v, .cpu a, .cpu b⟩
  | tx h =>
    obtain ⟨v, a, b⟩ := h.cut k le
    exact ⟨v, .tx a, .tx b⟩
  | @join n s u m t a b left right =>
    by_cases early : k ≤ n
    · obtain ⟨v, x, y⟩ := left k early
      rw [show n+m-k = (n-k)+m by omega]
      exact ⟨v, x, .join y b⟩
    · obtain ⟨v, x, y⟩ := right (k-n) (by omega)
      have front := a.join x
      rw [show n+(k-n) = k by omega] at front
      rw [show n+m-k = m-(k-n) by omega]
      exact ⟨v, front, y⟩

/-- Exact fuel in the combined resident projection, not hardware cycles. -/
structure Clock (st d : Status) (f : Mask.Supply) (s : S) (n : Nat) (t : S) : Prop where
  path : Flow st d f n s t
  done : endPC t.pc
  first : ∀ k, (∃ v, drive st d f k s = some v ∧ endPC v.pc) ↔ k = n
  cost : ∀ k, drive st d f k s ≠ none ↔ k ≤ n
  cuts : ∀ k ≤ n, ∃ v, drive st d f k s = some v ∧ Flow st d f k s v ∧ Flow st d f (n-k) v t

private theorem pastEnd {st d f i j s t} (run : drive st d f i s = some t) (done : endPC t.pc)
    (lt : i < j) : drive st d f j s = none := by
  have stop : tick st d f t = none := by
    unfold endPC at done
    have off : ¬ Site t.pc := by unfold Site; omega
    have halt : Mask.stopped t.pc := Or.inr (done.imp_right Or.inr)
    rw [tick, ite_eq_right off, Mask.advance, ite_eq_right (by omega), Mask.step, ite_eq_left halt]
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le lt
  rw [eq, Nat.succ_add, ← Nat.add_succ, drive_add, run, Option.bind_some, drive, stop]
  rfl

theorem Flow.clock {st d f n s t} (p : Flow st d f n s t) (done : endPC t.pc) : Clock st d f s n t := by
  have cost (k : Nat) : drive st d f k s ≠ none ↔ k ≤ n := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => h (pastEnd p.run done lt)
    · intro le
      obtain ⟨_, a, _⟩ := p.cut k le
      rw [a.run]
      exact nofun
  have early {k v} (run : drive st d f k s = some v) (lt : k < n) : ¬endPC v.pc :=
    fun h => (cost n).mpr (Nat.le_refl _) (pastEnd run h lt)
  refine ⟨p, done, ?_, cost, ?_⟩
  · intro k
    constructor
    · rintro ⟨v, run, h⟩
      exact Nat.le_antisymm ((cost k).mp (by rw [run]; exact nofun))
        (Nat.le_of_not_gt fun lt => early run lt h)
    · rintro rfl
      exact ⟨t, p.run, done⟩
  · intro k le
    obtain ⟨v, a, b⟩ := p.cut k le
    exact ⟨v, a.run, a, b⟩

#print axioms Flow.cut
#print axioms Flow.clock

end FormLang.Architecture.ServiceResidentWitnessElf.Done
