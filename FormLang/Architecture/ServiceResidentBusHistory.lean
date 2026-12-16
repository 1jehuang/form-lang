import FormLang.Architecture.ServiceResidentScrubAccess

/-! Byte bounds for partial histories in the sequential resident projection only. -/
namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe
open ServiceResidentWipe.Scrub (chronology)

theorem permitted {b} {ws : List Nat} (h : ServiceResidentWipe.check b)
    (part : ∃ xs, (writes b).reverse = xs ++ ws) (a : Nat)
    (cov : Covers ws.reverse a) : Written a := by
  rw [chronology part] at cov
  obtain ⟨p, hit, lo, hi⟩ := cov
  exact (store_coverage h a).mp ⟨p, List.mem_of_mem_take hit, lo, hi⟩

theorem probed {b} {ps : List Nat} (h : ServiceResidentWipe.check b)
    (part : ∃ xs, (reads b).reverse = xs ++ ps) {a : Nat} (hit : a ∈ ps)
    (p : Nat) (lo : a ≤ p) (hi : p < a + 8) : Scanned p := by
  have seen : a ∈ ps.reverse := List.mem_reverse.mpr hit
  rw [chronology part] at seen
  exact (scan_coverage h p).mp ⟨a, List.mem_of_mem_take seen, lo, hi⟩

#print axioms permitted
#print axioms probed
end FormLang.Architecture.ServiceResidentBus
