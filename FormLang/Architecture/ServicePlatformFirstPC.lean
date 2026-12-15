import FormLang.Architecture.ServicePlatformUserWalk

namespace FormLang.Architecture.ServicePlatformFirstPC

open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserSeed ServicePlatformUserWalk

/-- Accept a walk only at the first-job gate, retaining its concrete memory. -/
private def gate (result : Option (Nat × XSt × Bytes)) : Option (XSt × Bytes) := do
  let (pc,y,m) ← result
  guard (pc == 0x10011b)
  return (y,m)

/-- Word-machine projection used to prove the exact length at the gate. -/
def returned (ram : Bytes) (ts : List Tenant) := gate (ServicePlatformStepLaunch.walked ram ts)

/-- The first job actually uses the walk starting with the physical CALL store. -/
def resume (ram : Bytes) (ts : List Tenant) := gate (physical ram ts)

theorem exact_return {ram z k} (c : ServicePlatformStepLaunch.Connected ram z k)
    (ts : List Sys.KBootPages.Tenant) :
    returned ram ts = if ts.length = k then
      some (z,ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte z)) else none := by
  unfold returned gate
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

private theorem same_gate {ram : Bytes} {a b : Option (Nat × XSt × Bytes)}
    (p : Projects ram a b) : gate b = (gate a).map fun (x,m) => (x,backing ram m) := by
  cases a with
  | none => rw [show b = none from p]; rfl
  | some triple =>
    obtain ⟨pc,x,m⟩ := triple
    simp only [Projects] at p
    rw [p.1]
    by_cases eq : pc = 0x10011b <;> simp [gate,guard,eq] <;> rfl

theorem physical_return {initial ram z k} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformStepLaunch.Connected ram z k) (ts : List Tenant) :
    resume ram ts = if ts.length = k then
      some (z,backing ram (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte z)))
      else none := by
  have r := same_gate (project h c ts)
  rw [← returned,exact_return c] at r
  unfold resume
  rw [r]
  split <;> rfl

#print axioms physical_return
#print axioms exact_return
end FormLang.Architecture.ServicePlatformFirstPC
