import FormLang.Architecture.ServiceResidentReviewReady
import FormLang.Architecture.ServiceResidentReviewPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResident

/-- The projected tape begins with the checked header, independently of its tail. -/
theorem offer {h m xs u n bs t} (v : Grant.Verified h m xs u n bs t)
    (tail : Nat → UInt8) : h.Valid ∧
    Raw.window (Grant.offered t.input tail) 0 h.bytes.length = h.bytes := by
  have hdr : h.Valid ∧ ∃ rest, t.input = h.bytes ++ rest := by
    have run := v.run
    generalize t.input = input at run ⊢
    generalize t.output = output at run
    generalize t.entries = entries at run
    cases run with
    | run valid _ => exact ⟨valid, _, rfl⟩
  obtain ⟨valid, rest, eq⟩ := hdr
  refine ⟨valid, ?_⟩
  rw [eq]
  apply List.ext_getElem
  · rw [Raw.window_length]
  · intro k _ hk
    simp [Raw.window, Grant.offered, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

#print axioms offer
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
