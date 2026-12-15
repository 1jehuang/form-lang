import FormLang.Architecture.ServiceResidentRawFork

/-! Truncation preserves completed projected walks and ends a permanent idle wait. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

def interrupt (status : ServicePilotWirePoll.Status) (n : Nat) : ServicePilotWirePoll.Status :=
  fun k => if k < n then status k else 0x1e

theorem still {status ops j xs pass n} (r : Traffic.Walk status 0 ops j pass xs) (ge : j ≤ n) :
    Traffic.Walk (interrupt status n) 0 ops j pass xs :=
  Abort.causal r fun _ _ lt => ite_eq_left (Nat.lt_of_lt_of_le lt ge)

theorem forced {status ops j xs n} (r : Traffic.Walk status 0 xs j true xs)
    (idle : ∀ k, Traffic.Quiet status false j k)
    (rest : ∃ a tail, ops = xs ++ Traffic.Op.idle a :: tail) (ge : j ≤ n) :
    Traffic.Walk (interrupt status n) 0 ops (n+1) false xs := by
  obtain ⟨a, tail, rfl⟩ := rest
  have cut := Nat.add_sub_of_le ge
  have quiet : Traffic.Quiet (interrupt status n) false j (n-j) := by
    intro k hk
    have lt : j+k < n := by omega
    simp only [interrupt, ite_eq_left lt]
    exact idle (n-j) k hk
  have bad : interrupt status n (j+(n-j)) &&& 0x1e ≠ 0 := by
    rw [cut, interrupt, ite_eq_right (Nat.lt_irrefl n)]
    decide
  simpa only [cut] using Traffic.error_at (op := .idle a) (still r ge) quiet bad
    (by intro h; cases h) tail

#print axioms still
#print axioms forced
end FormLang.Architecture.ServiceResident.Raw
