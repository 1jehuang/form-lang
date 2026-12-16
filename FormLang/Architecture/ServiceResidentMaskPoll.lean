import FormLang.Architecture.ServiceResidentMaskDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

private theorem low_prefix {s : Status} {i n : Nat}
    (prior : ∀ k < n, idleAt s i k = 0x47f) : Quiet s false i n := by
  intro k lt
  have h := prior k lt
  by_cases clean : s (i+k) &&& 0x1e = 0 <;> by_cases miss : s (i+k) &&& 1 = 0 <;>
    simp [idleAt, idle_pc, clean, miss] at h ⊢

theorem low_ok {s : Status} {i j : Nat} {v : UInt8} (p : Poll s i (.idle v) j true) :
    ∃ n, j = i+n+1 ∧ Quiet s false i n ∧ Ready s false (i+n) := by
  rw [Poll, ite_eq_left (by rfl)] at p
  obtain ⟨n, endAt, prior, stop⟩ := p
  refine ⟨n, endAt, low_prefix prior, ?_⟩
  by_cases clean : s (i+n) &&& 0x1e = 0 <;> by_cases miss : s (i+n) &&& 1 = 0 <;>
    simp [Ready, idleAt, idle_pc, clean, miss] at stop ⊢

theorem low_bad {s : Status} {i j : Nat} {v : UInt8} (p : Poll s i (.idle v) j false) :
    ∃ n, j = i+n+1 ∧ Quiet s false i n ∧ s (i+n) &&& 0x1e ≠ 0 := by
  rw [Poll, ite_eq_left (by rfl)] at p
  obtain ⟨n, endAt, prior, stop⟩ := p
  refine ⟨n, endAt, low_prefix prior, ?_⟩
  intro clean
  by_cases miss : s (i+n) &&& 1 = 0 <;> simp [idleAt, idle_pc, clean, miss] at stop

theorem low_wait (s : Status) (i : Nat) (v : UInt8) :
    (∀ n, Quiet s false i n) ↔ ¬ ∃ j ok, Poll s i (.idle v) j ok := by
  constructor
  · rintro never ⟨j, ok, p⟩
    exact no_idle_timeout (by rfl) never p
  intro none n
  induction n with
  | zero => exact fun k lt => absurd lt (Nat.not_lt_zero k)
  | succ n ih =>
    intro k lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
    · exact ih k before
    by_cases clean : s (i+k) &&& 0x1e = 0
    · refine ⟨clean, ?_⟩
      apply Classical.byContradiction
      intro hit
      exact none ⟨_, true, ready (op := .idle v) ih ⟨clean, hit⟩ (by simp [Traffic.Op.waits])⟩
    · exact False.elim (none ⟨_, false, errored (op := .idle v) ih clean (by simp [Traffic.Op.waits])⟩)

#print axioms low_ok
#print axioms low_bad
#print axioms low_wait

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
