import FormLang.Architecture.ServicePlatformStepLaunch

namespace FormLang.Architecture.ServicePlatformFirstPC

/-- Accept a walk only at the first-job gate, retaining its concrete memory. -/
def returned (ram : BootByteWalk.Bytes) (ts : List Sys.KBootPages.Tenant) :
    Option (Backend.X64.XSt × BootByteWalk.Bytes) := do
  let (pc,y,m) ← ServicePlatformStepLaunch.walked ram ts
  guard (pc == 0x10011b)
  return (y,m)

theorem exact_return {ram z k} (c : ServicePlatformStepLaunch.Connected ram z k)
    (ts : List Sys.KBootPages.Tenant) :
    returned ram ts = if ts.length = k then
      some (z,ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte z)) else none := by
  unfold returned
  split
  next len => rw [(c.finish ts len).1]; rfl
  next len =>
    cases h : ServicePlatformStepLaunch.walked ram ts with
    | none => rfl
    | some result =>
      obtain ⟨pc,y,m⟩ := result
      obtain ⟨le,_,tail,_⟩ := c.cut ((c.walk_iff ts m).mp h).1
      have wrong : pc ≠ 0x10011b := by
        intro eq
        subst pc
        generalize hd : k - ts.length = d at tail
        cases tail with
        | refl => omega
        | cons _ step _ => rw [ServicePlatformStepCuts.stop] at step; contradiction
      simp [wrong, guard]

#print axioms exact_return
end FormLang.Architecture.ServicePlatformFirstPC
