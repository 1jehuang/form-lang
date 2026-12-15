import FormLang.Architecture.ServicePlatformTemplateRun

namespace FormLang.Architecture.ServicePlatformOnlineLimit
open ServicePlatformTemplateRun

theorem fits {w limit u rs} (ok : run w limit = some (u,rs)) :
    28529 + 3*u.reads ≤ 28529 + 3*limit := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (sound ok).complete.fits) _

theorem metered {w fuel u rs} (ok : run w ((fuel-28529)/3) = some (u,rs)) :
    28529 + 3*u.reads ≤ fuel ∧ 28886 ≤ 28529 + 3*u.reads := by
  have cap := (sound ok).complete.fits
  -- A successful prefix cannot have the zero limit produced by truncated subtraction.
  have minimum := (sound ok).complete.first.2.2
  omega

private theorem extend {v limit u rs cap} (ok : ServicePlatformBootRun.run v limit = some (u,rs))
    (le : u.reads ≤ cap) : ServicePlatformBootRun.run v cap = some (u,rs) :=
  ServicePlatformBootStable.future ok (other := v.lsr) (fun _ _ => rfl) le

theorem cutoff {w limit u rs} (ok : run w limit = some (u,rs)) (fuel : Nat) :
    run w ((fuel-28529)/3) = if 28529 + 3*u.reads ≤ fuel then some (u,rs) else none := by
  have c := sound ok
  rw [run, ite_eq_left (beq_iff_eq.mpr c.original)]
  split
  · exact extend c.executed (by omega)
  · have minimum := c.complete.first.2.2
    exact ServicePlatformBootStable.earlier (cap := (fuel-28529)/3) c.executed (by omega)

#print axioms fits
#print axioms metered
#print axioms cutoff
end FormLang.Architecture.ServicePlatformOnlineLimit
