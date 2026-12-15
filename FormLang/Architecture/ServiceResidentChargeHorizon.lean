import FormLang.Architecture.ServiceResidentChargePrefix
import FormLang.Architecture.ServiceResidentOwner

namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

variable {xs ys : List Traffic.Op} {next : Nat}

/-- A longer resident RX projection preserves each account's entries and debits.
A terminal receipt already determines the entire projected ledger. -/
theorem extendsAt (l : Raw.Receipt ram x f status d limit j xs p)
    (r : Raw.Receipt other y g status d next k ys q) (ge : limit ≤ next) (fits : 16*next < 2^64) :
    let es := ledger (Traffic.stream false xs)
    let fs := ledger (Traffic.stream false ys)
    ∃ more, fs = es ++ more ∧ (p ≠ .online → more = []) ∧ ∀ i,
      owned i fs = owned i es ++ owned i more ∧
      charges i fs = charges i es ++ charges i more ∧
      ((owned i fs).map Entry.charge).sum =
        ((owned i es).map Entry.charge).sum + ((owned i more).map Entry.charge).sum := by
  obtain ⟨_, ⟨tail, rfl⟩, stop⟩ := l.prefix r ge fits
  obtain ⟨more, grow⟩ := grows (Traffic.stream false xs) (Traffic.stream false tail)
  rw [← Traffic.stream_append] at grow
  refine ⟨more, grow, ?_, ?_⟩
  · intro done
    rw [← (stop done).2.1] at grow
    simpa using grow.symm
  · intro i
    simp only [grow, charges, owned, List.filter_append, List.map_append, List.sum_append, and_self]

#print axioms extendsAt
end FormLang.Architecture.ServiceResident.Charge
