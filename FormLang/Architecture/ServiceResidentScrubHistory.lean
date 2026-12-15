import FormLang.Architecture.ServiceResidentScrubCore

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

private def Adds (s t : S) : Prop :=
  (∃ xs, t.stores = xs ++ s.stores) ∧ (∃ ys, t.probes = ys ++ s.probes) ∧
  t.stores.length + t.probes.length ≤ s.stores.length + s.probes.length + 1

private theorem unchanged (s t : S) (w : t.stores = s.stores) (r : t.probes = s.probes) :
    Adds s t := by
  exact ⟨⟨[], w⟩, ⟨[], r⟩, by rw [w,r]; exact Nat.le_succ _⟩

private theorem repAdds {rd test len s t} (h : rep rd test len s = some t) : Adds s t := by
  unfold rep at h
  split at h
  · cases h
    exact unchanged _ _ rfl rfl
  unfold guard at h
  split at h
  · cases test with
    | false =>
      cases h
      exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, by simp [Nat.add_right_comm]⟩
    | true =>
      cases hv : rd s.stores (s.r 7) <;> simp [hv] at h
      subst t
      exact ⟨⟨[], rfl⟩, ⟨[_], rfl⟩, Nat.le_refl _⟩
  · cases h

private theorem actAdds {rd op len s t} (h : act rd op len s = some t) : Adds s t := by
  unfold act at h
  split at h
  · cases h
  cases op <;> first
    | exact repAdds h
    | cases h <;> exact unchanged _ _ rfl rfl
    | cases h <;> exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, by simp [Nat.add_right_comm]⟩

theorem Path.histories {rd s t k} (p : Path rd s t k) :
    (∃ xs, t.stores = xs ++ s.stores) ∧ (∃ ys, t.probes = ys ++ s.probes) ∧
    t.stores.length + t.probes.length ≤ s.stores.length + s.probes.length + k := by
  induction p with
  | refl => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, Nat.le_refl _⟩
  | step _ h _ ih =>
    obtain ⟨⟨w, hw⟩, ⟨r, hr⟩, bound⟩ := actAdds h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, rest⟩ := ih
    exact ⟨⟨x ++ w, by rw [hx, hw, List.append_assoc]⟩,
      ⟨y ++ r, by rw [hy, hr, List.append_assoc]⟩, by omega⟩

theorem Path.order {rd s t k} (p : Path rd s t k) :
    ∀ a, ¬ Covers t.stores a → ¬ Covers s.stores a := by
  obtain ⟨xs, h⟩ := p.histories.1
  rintro a hn ⟨b, hb, range⟩
  rw [h] at hn
  exact hn ⟨b, List.mem_append.mpr (.inr hb), range⟩

#print axioms Path.histories
#print axioms Path.order
end FormLang.Architecture.ServiceResidentWipe.Scrub
