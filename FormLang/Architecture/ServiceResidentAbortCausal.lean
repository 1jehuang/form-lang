import FormLang.Architecture.ServiceResidentAbortCause

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic
open ServicePilotSerial (transfer)
open ServicePilotWirePoll (Status)

private theorem fixed_causal {s t : Status} {i j fuel : Nat} {tx pass : Bool}
    (run : transfer s tx i fuel = (j, pass)) :
    i ≤ j ∧ ((∀ n, i ≤ n → n < j → t n = s n) → transfer t tx i fuel = (j, pass)) := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_of_eq (Prod.mk.inj run).1, fun _ => run⟩
  | succ fuel ih =>
    rw [transfer] at run ⊢
    by_cases bad : (s i &&& 0x1e != 0) = true
    · rw [ite_eq_left bad] at run
      have lt : i < j := Nat.le_of_eq (Prod.mk.inj run).1
      exact ⟨Nat.le_of_lt lt, fun agree => by rw [agree i (Nat.le_refl _) lt, ite_eq_left bad, run]⟩
    rw [ite_eq_right bad] at run
    by_cases hit : (s i &&& (if tx then 0x20 else 1) != 0) = true
    · rw [ite_eq_left hit] at run
      have lt : i < j := Nat.le_of_eq (Prod.mk.inj run).1
      exact ⟨Nat.le_of_lt lt, fun agree => by
        rw [agree i (Nat.le_refl _) lt, ite_eq_right bad, ite_eq_left hit, run]⟩
    rw [ite_eq_right hit] at run
    obtain ⟨lt, replay⟩ := ih run
    refine ⟨Nat.le_of_lt lt, fun agree => ?_⟩
    rw [agree i (Nat.le_refl _) lt, ite_eq_right bad, ite_eq_right hit]
    exact replay fun n lo => agree n (by omega)

private theorem poll_causal {s t : Status} {i j op pass} (run : Poll s i op j pass) :
    i ≤ j ∧ ((∀ n, i ≤ n → n < j → t n = s n) → Poll t i op j pass) := by
  unfold Poll at run ⊢
  by_cases idle : op.waits
  · rw [ite_eq_left idle] at run ⊢
    obtain ⟨n, rfl, misses, exit⟩ := run
    refine ⟨by omega, fun agree => ⟨n, rfl, ?_, ?_⟩⟩
    · intro k lt
      unfold idleAt
      rw [agree (i+k) (by omega) (by omega)]
      exact misses k lt
    · unfold idleAt
      rw [agree (i+n) (by omega) (by omega)]
      exact exit
  · rw [ite_eq_right idle] at run ⊢
    exact fixed_causal run

private theorem walk_le {s : Status} {i ops j pass xs} (run : Walk s i ops j pass xs) : i ≤ j := by
  induction run with
  | done => exact Nat.le_refl _
  | stop p => exact (poll_causal (t := s) p).1
  | move p _ ih => exact Nat.le_trans (poll_causal (t := s) p).1 ih

/-- Only samples in the consumed half-open interval affect a finite walk. -/
theorem causal {s t : Status} {i ops j pass xs} (run : Traffic.Walk s i ops j pass xs)
    (agree : ∀ n, i ≤ n → n < j → t n = s n) : Traffic.Walk t i ops j pass xs := by
  induction run with
  | done => exact .done _
  | stop p => exact .stop ((poll_causal p).2 agree)
  | move p rest ih =>
    obtain ⟨le, replay⟩ := poll_causal (t := t) p
    exact .move (replay fun n lo hi => agree n lo (Nat.lt_of_lt_of_le hi (walk_le rest)))
      (ih fun n lo => agree n (Nat.le_trans le lo))

/-- Extending the schedule and changing unconsumed samples cannot undo a failure. -/
theorem no_later {s t : Status} {i ops j xs k pass ys} (run : Traffic.Walk s i ops j false xs)
    (agree : ∀ n, i ≤ n → n < j → t n = s n) (tail : List Traffic.Op)
    (other : Traffic.Walk t i (ops ++ tail) k pass ys) : k = j ∧ pass = false ∧ ys = xs :=
  other.unique ((causal run agree).cut tail)

#print axioms causal
#print axioms no_later

end FormLang.Architecture.ServiceResident.Abort
