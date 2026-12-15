import FormLang.Architecture.ServiceResidentTraffic
import FormLang.Architecture.ServiceResidentAbortCause

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf.Traffic
open ServicePilotWirePoll (Status)

theorem first {s : Status} {i j : Nat} {a b xs : List Op}
    (stopped : Walk s i (a ++ b) j false xs) :
    Walk s i a j false xs ∨
      ∃ k ys, Walk s i a k true a ∧ Walk s k b j false ys ∧ xs = a ++ ys := by
  induction a generalizing i xs with
  | nil => exact .inr ⟨i, xs, .done i, stopped, rfl⟩
  | cons op a ih =>
    rw [List.cons_append] at stopped
    cases stopped with
    | stop bad => exact .inl (.stop bad)
    | move good tail =>
      rcases ih tail with bad | ⟨k, ys, front, rest, rfl⟩
      · exact .inl (.move good bad)
      · exact .inr ⟨k, ys, .move good front, rest, rfl⟩

theorem finite (s : Status) (i : Nat) (ops : List Op) (fixed : idles ops = 0) :
    ∃ (j : Nat) (pass : Bool) (xs : List Op), Walk s i ops j pass xs ∧
      i + xs.length + (if pass then 0 else 1) ≤ j ∧
      j ≤ i + (xs.length + (if pass then 0 else 1))*1000000 ∧
      (pass = true → xs = ops) := by
  induction ops generalizing i with
  | nil => exact ⟨i, true, [], .done i, by simp⟩
  | cons op ops ih =>
    have mode : op.waits = false := by
      cases e : op.waits with
      | false => rfl
      | true => simp [idles, e] at fixed
    have next : idles ops = 0 := by simpa [idles, mode] using fixed
    have existsPoll : ∃ j pass, Poll s i op j pass := by
      simp only [Poll, mode, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, (Prod.eta _).symm⟩
    obtain ⟨k, pass, step⟩ := existsPoll
    obtain ⟨lo, hi⟩ := bounds mode step
    cases pass with
    | false => exact ⟨k, false, [], .stop step, by simp; omega⟩
    | true =>
      obtain ⟨j, ok, xs, tail, lower, upper, eq⟩ := ih k next
      refine ⟨j, ok, op :: xs, .move step tail, ?_, ?_, fun h => congrArg (op :: ·) (eq h)⟩
      all_goals rw [List.length_cons]; omega

theorem idle (s : Status) (i : Nat) (x : UInt8) :
    (∀ n, Quiet s false i n) ∨ ∃ j pass, Poll s i (.idle x) j pass := by
  by_cases exit : ∃ j pass, Poll s i (.idle x) j pass
  · exact .inr exit
  left
  intro n
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro k lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | rfl
    · exact ih k h
    · have clean : s (i+k) &&& 0x1e = 0 := by
        apply Classical.byContradiction
        intro bad
        exact exit ⟨_, false, errored ih bad (by intro h; cases h)⟩
      refine ⟨clean, ?_⟩
      apply Classical.byContradiction
      intro hit
      exact exit ⟨_, true, ready ih ⟨clean, hit⟩ (by intro h; cases h)⟩

#print axioms first
#print axioms finite
#print axioms idle

end FormLang.Architecture.ServiceResident.Abort
