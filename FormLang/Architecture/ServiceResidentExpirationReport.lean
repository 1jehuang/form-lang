import FormLang.Architecture.ServiceResidentExpirationBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open BootByteWalk (Bytes)
open ServiceResidentWipe.Scrub (S)

/-- Reason about the scan verdict independently of the concrete list of
read addresses. The failure entry cannot return the success status. -/
theorem reported {v : S} {m : Bytes} {rd : ServiceResidentWipe.Scrub.Reader}
    {ans : Option Nat}
    (seen : ServiceResidentWipe.observe resident false (rd (ServiceResidentWipe.writes resident).reverse) = ans)
    (last : ServiceResidentWipe.Scrub.Last (ServiceResidentWipe.Scrub.ram m) rd v ans)
    (out : v.out ≠ none) : ∃ status, Output v status := by
  rw [ServiceResidentWipe.observe, ServiceResidentWipe.decoded Expired.resident_wipe] at seen
  generalize (ServiceResidentWipe.scan (rd (ServiceResidentWipe.writes resident).reverse)
    (ServiceResidentWipe.reads resident)).equal = equal at seen
  subst ans
  cases equal with
  | none => exact False.elim (out last.1)
  | some ok =>
    cases ok
    · exact ⟨0x12, Or.inr rfl, last⟩
    · exact ⟨0x11, Or.inl rfl, last⟩


#print axioms reported
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
