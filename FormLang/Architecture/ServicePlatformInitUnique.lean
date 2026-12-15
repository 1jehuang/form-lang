import FormLang.Architecture.ServicePlatformInitLane
import FormLang.Backend.X64Guest

namespace FormLang.Architecture.ServicePlatformInitUnique

/-- Both images decode to the same lowered body, regardless of ledger witnesses. -/
theorem decision {b b' i op pc x y y' m m' n n' k k'}
    (a : ServicePlatformInitLane.Decision b i op pc x y m n k)
    (d : ServicePlatformInitLane.Decision b' i op pc x y' m' n' k') :
    y = y' ∧ k = k' := by
  obtain ⟨v, ⟨body, dec, steps, stop, _⟩, _, rfl⟩ := a.path
  obtain ⟨w, ⟨body', dec', steps', _, _⟩, _, rfl⟩ := d.path
  have same := dec.1.symm.trans dec'.1
  injection same with eq
  subst body'
  obtain ⟨rfl, count⟩ := Backend.X64.ret_det stop steps steps'
  exact ⟨rfl, count⟩

theorem lane {b b' i x y y' m m' n n' k k'}
    (a : ServicePlatformInitLane.Lane b i x y m n k)
    (d : ServicePlatformInitLane.Lane b' i x y' m' n' k') :
    y = y' ∧ k = k' := by
  obtain ⟨_, _, _, _, res, dis, rfl⟩ := a.calls
  obtain ⟨_, _, _, _, res', dis', rfl⟩ := d.calls
  obtain ⟨rfl, rfl⟩ := decision res res'
  obtain ⟨out, rfl⟩ := decision dis dis'
  exact ⟨out, rfl⟩

#print axioms decision
#print axioms lane
end FormLang.Architecture.ServicePlatformInitUnique
