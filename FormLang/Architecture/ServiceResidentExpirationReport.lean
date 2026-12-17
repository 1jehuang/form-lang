import FormLang.Architecture.ServiceResidentExpirationBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open BootByteWalk (Bytes)
open ServiceResidentWipe.Scrub (S)

-- The constructor-name linter unfolds the concrete scan past its recursion limit.
set_option linter.constructorNameAsVariable false in
theorem reported {v : S} {m : Bytes} {rd : ServiceResidentWipe.Scrub.Reader}
    (last : ServiceResidentWipe.Scrub.Last (ServiceResidentWipe.Scrub.ram m) rd v
      (ServiceResidentWipe.observe resident false (rd (ServiceResidentWipe.writes resident).reverse)))
    (out : v.out ≠ none) : ∃ status, Output v status := by
  rw [ServiceResidentWipe.observe, ServiceResidentWipe.decoded Expired.resident_wipe] at last
  generalize (ServiceResidentWipe.scan (rd (ServiceResidentWipe.writes resident).reverse)
    (ServiceResidentWipe.reads resident)).equal = equal at last
  cases equal with
  | none => exact False.elim (out last.1)
  | some ok =>
    cases ok
    · exact ⟨0x12, Or.inr rfl, last⟩
    · exact ⟨0x11, Or.inl rfl, last⟩


#print axioms reported
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
