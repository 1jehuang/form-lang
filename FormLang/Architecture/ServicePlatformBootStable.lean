import FormLang.Architecture.ServicePlatformBootRun

namespace FormLang.Architecture.ServicePlatformBootStable
open ServicePlatformBootRun
open ServicePlatformPaidSerial (plan plan_eq)
open ServicePlatformPaidSafety (Budget safe)

private theorem budget {w : World} {n l i u out} (v : Valid w)
    (done : terminal w 60 n 62 l i = some (u,out)) : Budget w.lsr u.reads n l i := by
  obtain ⟨_,start⟩ := ServicePlatformInstallPrice.uniform v.handoff
  exact (safe v.handoff (start w.initial w.gf) done).budget

/-- Only the consumed UART prefix matters, including for the full DMA reply log. -/
theorem future {w : World} {limit u rs} (ok : run w limit = some (u,rs))
    {other : Nat → Nat} (same : ∀ a, a < u.reads → other a = w.lsr a)
    {cap : Nat} (fits : u.reads ≤ cap) : run {w with lsr := other} cap = some (u,rs) := by
  obtain ⟨v,_,n,l,i,out,_,done,rfl⟩ := ServicePlatformBootRun.split ok
  obtain ⟨a,b,cost,hn,hl⟩ := budget v done
  have planned : plan other cap = some (u.reads,n,l,i) :=
    plan_eq.mpr ⟨⟨a,b,ServicePlatformSerialCosts.move cost (fun k hk => by rw [same k hk]),hn,hl⟩,fits⟩
  have moved : terminal {w with lsr := other} 60 n 62 l i = some (u,out) :=
    ServicePlatformPaidTerminal.transfer done same
  have valid : Valid {w with lsr := other} := v
  unfold run
  simp only [planned,Option.bind_some,factor valid,moved,Option.map_some]
  rfl

theorem earlier {w : World} {limit u rs} (ok : run w limit = some (u,rs))
    {cap : Nat} (less : cap < u.reads) : run w cap = none := by
  obtain ⟨v,_,_,_,_,_,_,done,_⟩ := ServicePlatformBootRun.split ok
  have short := (ServicePlatformBootPlan.first (budget v done)).2.1 cap less
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro p h
  exact Nat.not_le_of_lt short ((accepted w cap).mp (Option.isSome_of_eq_some h)).2.2.2

#print axioms future
#print axioms earlier
end FormLang.Architecture.ServicePlatformBootStable
