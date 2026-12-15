import FormLang.Architecture.ServicePlatformVoluntaryRun
import FormLang.Architecture.ServicePlatformPaidReads

namespace FormLang.Architecture.ServicePlatformVoluntaryTimeline
open ServicePlatformVoluntaryRun

private theorem monoStep {lsr m s t} (p : step lsr m s = some t) : s.reads ≤ t.reads := by
  unfold step at p
  cases h : ServicePlatformSettleDispatchRun.step lsr m s with
  | some u =>
    rw [h] at p
    cases Option.some.inj p
    have one : ServicePlatformSettleDispatchRun.run lsr m 1 s = some t := by
      rw [ServicePlatformSettleDispatchRun.run, ServicePlatformHandlerRun.run, h]
      rfl
    exact (ServicePlatformPaidReads.bounds one).1
  | none =>
    rw [h, Option.orElse_none] at p
    split at p
    · obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp q
      cases Option.some.inj e
      exact Nat.le_refl _
    obtain ⟨⟨op,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp p
    cases op <;> exact Nat.le_refl _

private theorem mono {lsr m n s t} (p : run lsr m n s = some t) : s.reads ≤ t.reads := by
  induction n generalizing s with
  | zero => cases Option.some.inj p; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,h,q⟩ := Option.bind_eq_some_iff.mp p
    exact Nat.le_trans (monoStep h) (ih q)

theorem cut {lsr m n s t} (p : run lsr m n s = some t) (endPC : t.pc = 0x100337)
    (same : s.reads = t.reads) (j : Nat) (le : j ≤ n) :
    ∃ u, run lsr m j s = some u ∧ run lsr m (n-j) u = some t ∧
      u.reads = s.reads ∧ (u.pc = 0x100337 ↔ j = n) := by
  obtain ⟨u,a,b⟩ := ServicePlatformHandlerRun.split p j le
  refine ⟨u,a,b,Nat.le_antisymm (same.symm ▸ mono b) (mono a),?_,?_⟩
  · exact fun h => (ServicePlatformVoluntaryRun.exact p endPC j).mp ⟨u,a,h⟩
  · rintro rfl
    cases Option.some.inj (a.symm.trans p)
    exact endPC

#print axioms cut
end FormLang.Architecture.ServicePlatformVoluntaryTimeline
