import FormLang.Architecture.ServicePlatformBoot

namespace FormLang.Architecture.ServicePlatformOnlineBudget
open ServicePlatformBootRun

/-- The fixed charge is installation, schedule, switches and user code
(449 + 782 + 114 + 326). Each additional poll costs three instructions. -/
theorem exact {w : World} {fuel u rs left} :
    (∃ n l i, raw w 60 n 62 l i = some (u,rs) ∧ fuel = 1671 + (n+l+i) + left) ↔
    run w ((fuel-28529)/3) = some (u,rs) ∧ fuel = 28529 + 3*u.reads + left := by
  constructor
  · rintro ⟨n,l,i,ok,paid⟩
    have v := (ServicePlatformBootRun.exact.mp (Option.isSome_of_eq_some ok)).1
    have mapped := ok
    rw [factor v] at mapped
    obtain ⟨⟨a,out⟩,ran,h⟩ := Option.map_eq_some_iff.mp mapped
    have eq : a = u := congrArg Prod.fst h
    subst a
    obtain ⟨_,start⟩ := ServicePlatformInstallPrice.uniform v.handoff
    have safe := ServicePlatformPaidSafety.safe v.handoff (start w.initial w.gf) ran
    have price := safe.subtotal
    have fits : u.reads ≤ (fuel-28529)/3 := by omega
    refine ⟨?_,by omega⟩
    rw [run,ServicePlatformPaidSerial.plan_eq.mpr ⟨safe.budget,fits⟩]
    exact ok
  · rintro ⟨ok,paid⟩
    have done := ServicePlatformBoot.complete ok
    obtain ⟨_,n,l,i,out,s⟩ := done.stages
    refine ⟨n,l,i,?_,?_⟩
    · rw [factor done.valid,s.ran,s.replies]
      rfl
    · rw [s.safe.subtotal]
      omega

#print axioms exact
end FormLang.Architecture.ServicePlatformOnlineBudget
