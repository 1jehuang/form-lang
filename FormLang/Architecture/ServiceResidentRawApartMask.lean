import FormLang.Architecture.ServiceResidentRawFork

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem mask_prefix {m n : Nat} (mf : m < 2^16) (nf : n < 2^16) (ne : m ≠ n)
    (ps : List (Nat × Bytes)) : Fork (masked m) (Traffic.intake ⟨n,ps⟩) := by
  have apart : Apart (putLE 2 m) (⟨n,ps⟩ : Batch).bytes := by
    intro l r eq
    rw [Batch.bytes, List.append_assoc] at eq
    have same := congrArg (getLE 2) eq
    rw [getLE_putLE 2 m l mf, getLE_putLE 2 n _ nf] at same
    exact ne (congrArg Prod.fst (Option.some.inj same))
  exact apart.intake

theorem mask_apart {m n} (mf : m < 2^16) (nf : n < 2^16) (ne : m ≠ n) :
    Fork (masked m) (masked n) :=
  mask_prefix mf nf ne []

theorem mask_wide {m} {h : Header} {n ps lane len} (mf : m < 2^16)
    (off : m = 0 ∨ m &&& h.enabled ≠ m) (bad : Oversize h n ps lane len) :
    Fork (masked m) (wide n ps len) := by
  have ne : m ≠ n := by
    rintro rfl
    exact off.elim bad.nz (fun no => no bad.subset)
  simpa only [List.append_nil, wide] using
    (mask_prefix mf bad.fits ne ps).suffix [] (Traffic.receive (putLE 2 len))

#print axioms mask_apart
#print axioms mask_wide
end FormLang.Architecture.ServiceResident.Raw
