import FormLang.Architecture.ServiceResidentBusCut

namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServicePilotLiveDecode (bytes)
open ServiceResidentWitnessElf

/-- Sequential resident agreement for mapped entries initially equal outside
written bytes, with equal status and external event order. -/
theorem agree {w pc c k w' pc' c' k' ie ie' f f' q q' u u' m m' rs rs' v}
    (p : Mapped w pc c k) (p' : Mapped w' pc' c' k')
    (r : executeAt w pc ie f q = some (u,m,rs))
    (r' : executeAt w' pc' ie' f' q' = some (u',m',rs'))
    (out : u.out = some (0xf4,v)) (out' : u'.out = some (0xf4,v))
    (same : ∀ a, ¬ Written a → bytes w a = bytes w' a) (order : events q = events q') :
    m = m' ∧ rs = rs' ∧ Visible (bytes w) (bytes w') u u' := by
  obtain ⟨left, rfl, rfl⟩ := cut p r
  obtain ⟨right, rfl, rfl⟩ := cut p' r'
  have vis := Linked.agree p.toLinked p'.toLinked left right out out' same
  have eq := commute p.ready (permitted Return.wipeCode (cover p left).2.1) (events q)
  rw [vis.2.2.2.2.2.2, order, commute p'.ready
    (permitted Return.wipeCode (cover p' right).2.1)] at eq
  unfold traffic
  rw [order]
  exact ⟨(Prod.mk.inj eq.symm).1, (Prod.mk.inj eq.symm).2, vis⟩

#print axioms agree
end FormLang.Architecture.ServiceResidentBus
