import FormLang.Architecture.ServiceResidentAbortWalk
import FormLang.Architecture.ServiceResidentAbortIdle

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf.Traffic
open ServicePilotWirePoll (Status pump)

/-- The suffix budget starts only after the idle poll succeeds. -/
def Window (s : Status) (i : Nat) (x : UInt8) (tail : List Op)
    (j : Nat) (pass : Bool) (xs : List Op) : Prop :=
  (pass = false ∧ xs = [] ∧ Poll s i (.idle x) j false) ∨
  ∃ k ys, Poll s i (.idle x) k true ∧ xs = .idle x :: ys ∧
    Walk s k tail j pass ys ∧ pump s 1000000 k (project tail) = ⟨j, pass, project ys⟩ ∧
    k + ys.length + (if pass then 0 else 1) ≤ j ∧
    j ≤ k + (ys.length + (if pass then 0 else 1))*1000000 ∧
    j ≤ k + tail.length*1000000

theorem clock (s : Status) (i : Nat) (x : UInt8) (tail : List Op) (fixed : idles tail = 0) :
    ((∀ n, Quiet s false i n) ∧ ∀ j pass xs, ¬ Walk s i (.idle x :: tail) j pass xs) ∨
    ∃ j pass xs, Walk s i (.idle x :: tail) j pass xs ∧ Window s i x tail j pass xs ∧
      (pass = true → xs = .idle x :: tail) := by
  rcases idle s i x with quiet | ⟨k, pass, poll⟩
  · refine .inl ⟨quiet, ?_⟩
    intro j pass xs walk
    cases walk with
    | stop bad => exact no_idle_timeout rfl quiet bad
    | move good _ => exact no_idle_timeout rfl quiet good
  right
  cases pass with
  | false => exact ⟨k, false, [], .stop poll, .inl ⟨rfl, rfl, poll⟩, by simp⟩
  | true =>
    obtain ⟨j, ok, ys, walk, lo, hi, full⟩ := finite s k tail fixed
    obtain ⟨zs, run, moved, limit⟩ := bounded_walk s k fixed
    obtain ⟨time, result, rfl⟩ := walk.unique run
    refine ⟨j, ok, .idle x :: ys, .move poll walk, .inr ⟨k, ys, poll, rfl, walk,
      ?_, lo, hi, time.symm ▸ limit⟩, fun h => congrArg (.idle x :: ·) (full h)⟩
    rw [time, result, moved]

#print axioms clock

end FormLang.Architecture.ServiceResident.Abort
