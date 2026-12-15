import FormLang.Architecture.ServicePlatformTemplateRun

namespace FormLang.Architecture.ServicePlatformOnlineStream
open ServicePlatformBootRun (World)
open ServicePlatformTemplateRun (run patch)

def clip (lsr : Nat → Nat) (limit i : Nat) := if i < limit then lsr i else 0

private theorem transfer {w v : World} {limit u rs}
    (eq : {w with lsr := v.lsr} = v)
    (agree : ∀ i, i < limit → v.lsr i = w.lsr i)
    (ok : ServicePlatformBootRun.run w limit = some (u,rs)) :
    ServicePlatformBootRun.run v limit = some (u,rs) := by
  have fits := (ServicePlatformBoot.complete ok).fits
  have moved := ServicePlatformBootStable.future ok (other := v.lsr)
    (fun i h => agree i (Nat.lt_of_lt_of_le h fits)) fits
  rw [eq] at moved
  exact moved

/-- Moving successes in both directions also preserves refusal. -/
theorem same {w : World} {other : Nat → Nat} {limit}
    (agree : ∀ i, i < limit → other i = w.lsr i) :
    run {w with lsr := other} limit = run w limit := by
  unfold run
  congr 1
  unfold patch
  apply Option.ext
  rintro ⟨u,rs⟩
  constructor
  · intro ok
    refine transfer ?_ ?_ ok
    · rfl
    · exact fun i h => (agree i h).symm
  · intro ok
    refine transfer ?_ ?_ ok
    · rfl
    · exact agree

theorem exact (w : World) (limit : Nat) :
    run {w with lsr := clip w.lsr limit} limit = run w limit := by
  apply same
  intro i h
  exact ite_eq_left h

#print axioms same
#print axioms exact
end FormLang.Architecture.ServicePlatformOnlineStream
