import FormLang.Architecture.ServicePlatformSerialSafety

namespace FormLang.Architecture.ServicePlatformSerialNoStale
open ServicePlatformTerminalRun (run)

theorem deterministic {initial ram scratch gf lsr s last t f n g l i u rs f₂ n₂ g₂ l₂ i₂ v qs}
    (h : ServicePlatform.Handoff initial ram)
    (a : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    (b : run ram scratch gf lsr s last t f₂ n₂ g₂ l₂ i₂ = some (v,qs)) :
    f = f₂ ∧ n = n₂ ∧ g = g₂ ∧ l = l₂ ∧ i = i₂ ∧ u = v ∧ rs = qs := by
  obtain ⟨_,_,launch⟩ := ServicePlatformLaunch.uniform h
  have left := ServicePlatformSerialSafety.safe h (launch ram gf) a
  have right := ServicePlatformSerialSafety.safe h (launch ram gf) b
  obtain ⟨_,hn,hl,hi⟩ := ServicePlatformSerialBudget.unique left.costs right.costs
  have hf := left.guests.1.trans right.guests.1.symm
  have hg := left.guests.2.trans right.guests.2.symm
  refine ⟨hf,hn,hg,hl,hi,?_⟩
  rw [hf,hn,hg,hl,hi] at a
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

/-- Samples beyond the successful run's consumed prefix cannot change any accepted result. -/
theorem future {initial ram scratch gf lsr other s last t f n g l i u rs f₂ n₂ g₂ l₂ i₂ v qs}
    (h : ServicePlatform.Handoff initial ram)
    (a : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    (agree : ∀ q, q < u.reads → other q = lsr q)
    (b : run ram scratch gf other s last t f₂ n₂ g₂ l₂ i₂ = some (v,qs)) :
    f = f₂ ∧ n = n₂ ∧ g = g₂ ∧ l = l₂ ∧ i = i₂ ∧ u = v ∧ rs = qs :=
  deterministic h (ServicePlatformSerialTransfer.complete a agree) b

#print axioms deterministic
#print axioms future
end FormLang.Architecture.ServicePlatformSerialNoStale
