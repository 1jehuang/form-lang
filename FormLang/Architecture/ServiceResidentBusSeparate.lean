import FormLang.Architecture.ServiceResidentBusCut

namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)

/-- Successful sequential cuts with the same ordered device requests agree
on exterior memory and device replies, even with different CPU histories. -/
theorem separate {w pc c k w' pc' c' k' ie ie' f f' q q' u u' m m' rs rs'}
    (p : Mapped w pc c k) (p' : Mapped w' pc' c' k')
    (r : executeAt w pc ie f q = some (u,m,rs))
    (r' : executeAt w' pc' ie' f' q' = some (u',m',rs'))
    (same : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved (bytes w) (bytes w'))
    (order : ServiceResidentDma.requests (events q) = ServiceResidentDma.requests (events q')) :
    Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved m m' ∧ rs = rs' := by
  obtain ⟨ran, rfl, rfl⟩ := cut p r
  obtain ⟨ran', rfl, rfl⟩ := cut p' r'
  obtain ⟨outside, replies⟩ := ServiceResidentDma.replies p.ready p'.ready same order
  refine ⟨?_, replies⟩
  intro a ha
  have miss : ¬ Covers u.stores.reverse a := fun hit =>
    ha (safe_write (permitted Return.wipeCode (cover p ran).2.1 a hit)).1
  have miss' : ¬ Covers u'.stores.reverse a := fun hit =>
    ha (safe_write (permitted Return.wipeCode (cover p' ran').2.1 a hit)).1
  rw [ram, ram, erase_exact, erase_exact, ite_eq_right miss, ite_eq_right miss']
  exact outside a ha

#print axioms separate
end FormLang.Architecture.ServiceResidentBus
