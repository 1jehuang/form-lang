import FormLang.Architecture.ServiceResidentConformReceipt

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open ServicePilotWirePoll (Status)

variable {d : Status} {input : List UInt8}

/-- A rejected comparison has a first differing byte inside the common prefix. -/
theorem mismatch {i limit : Nat} : overlap d i limit input = false ↔
    ∃ k, k < input.length ∧ i + k < limit ∧ input[k]? ≠ some (d (i+k)) ∧ Agrees d i (i+k) input := by
  rw [← Bool.not_eq_true, overlap_iff]
  constructor
  · induction limit with
    | zero => exact fun bad => (bad fun _ _ lt => (Nat.not_lt_zero _ lt).elim).elim
    | succ n ih =>
      intro bad
      by_cases prev : Agrees d i n input
      · apply Classical.byContradiction
        intro none
        apply bad
        intro k hk lt
        by_cases earlier : i + k < n
        · exact prev k hk earlier
        · have eq : i + k = n := by omega
          exact Classical.byContradiction fun ne => none ⟨k, hk, lt, ne, eq.symm ▸ prev⟩
      · obtain ⟨k, hk, lt, ne, same⟩ := ih prev
        exact ⟨k, hk, Nat.lt_succ_of_lt lt, ne, same⟩
  · rintro ⟨k, hk, lt, ne, _⟩ same
    exact ne (same k hk lt)

#print axioms mismatch

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
